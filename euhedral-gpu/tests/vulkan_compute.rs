//! Live-device integration tests for Vulkan SPIR-V modules, compute pipelines, specialization
//! constants, non-serializing launches, push-constant zero-padding, staging-ring argument spill,
//! and in-flight pipeline lifetime safety (skipped, passing, when no Vulkan loader, ICD, or
//! Vulkan 1.2+ device is present unless `EUHEDRAL_VULKAN_REQUIRED` is set).
#![cfg(feature = "vulkan")]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "integration test fixtures use bounded hang guards and synchronization helpers"
)]

use std::sync::Arc;
use std::time::{Duration, Instant};

use euhedral_gpu::vulkan::{
    MemoryBarrier, SPIRV_MAGIC, VulkanArgsMode, VulkanGpu, VulkanGpuOptions, VulkanKernelOptions,
    VulkanModule, vk,
};
use euhedral_gpu::{
    Args, CompileOptions, Dim3, Gpu, GpuError, Kernel, KernelOptions, Lane, LaneEnqueue,
    LaneStream, Launch, Module, Stream, StreamOptions, open_shared_lanes,
};
use euhedral_graph::{LaneId, RetireSlot, Timeline};
use euhedral_memory::vulkan::{
    StagingRingOptions, VulkanDevice, VulkanDeviceMemory, VulkanDeviceOptions, VulkanError,
    VulkanMemoryOptions,
};
use euhedral_memory::{Backend, LocationId};

const HANG_GUARD: Duration = Duration::from_secs(10);

fn skip(reason: &str) {
    eprintln!("DEVICE-TEST-SKIPPED: {reason}");
    assert!(
        std::env::var_os("EUHEDRAL_VULKAN_REQUIRED").is_none(),
        "EUHEDRAL_VULKAN_REQUIRED is set and the test would have skipped: {reason}"
    );
}

fn open_device(options: &VulkanDeviceOptions) -> Option<Arc<VulkanDevice>> {
    match VulkanDevice::open(0, options) {
        Ok(device) => Some(device),
        Err(VulkanError::Load(reason)) => {
            skip(&format!("no Vulkan loader ({reason})"));
            None
        }
        Err(VulkanError::NoDevice { count: 0, .. }) => {
            skip("no Vulkan physical devices found");
            None
        }
        Err(VulkanError::Call {
            call: "vkCreateInstance",
            code: vk::Result::ERROR_INCOMPATIBLE_DRIVER,
        }) => {
            skip("Vulkan loader has no compatible ICD (VK_ERROR_INCOMPATIBLE_DRIVER)");
            None
        }
        Err(VulkanError::Call {
            call: "vkEnumeratePhysicalDevices",
            code: vk::Result::ERROR_INITIALIZATION_FAILED,
        }) => {
            skip("Vulkan physical device enumeration failed (no ICD)");
            None
        }
        Err(VulkanError::Unsupported(reason)) => {
            skip(&format!("Vulkan 1.2+ baseline unsupported ({reason})"));
            None
        }
        Err(err) => panic!("unexpected VulkanDevice::open failure: {err}"),
    }
}

fn open_gpu(options: &VulkanGpuOptions) -> Option<Arc<VulkanGpu>> {
    let device = open_device(&options.device_options)?;
    Some(VulkanGpu::from_device(device, options).expect("VulkanGpu::from_device"))
}

fn wait_until(what: &str, mut cond: impl FnMut() -> bool) {
    let deadline = Instant::now() + HANG_GUARD;
    while !cond() {
        assert!(Instant::now() < deadline, "hang guard expired: {what}");
        std::thread::yield_now();
    }
}

// ---------------------------------------------------------------------------
// Minimal self-contained SPIR-V 1.5 / 1.6 compute binary word builder
// ---------------------------------------------------------------------------

const SPIRV_VERSION_1_5: u32 = 0x0001_0500;
const SPIRV_VERSION_1_6: u32 = 0x0001_0600;

const OP_MEMORY_MODEL: u32 = 14;
const OP_ENTRY_POINT: u32 = 15;
const OP_EXECUTION_MODE: u32 = 16;
const OP_CAPABILITY: u32 = 17;
const OP_TYPE_VOID: u32 = 19;
const OP_TYPE_BOOL: u32 = 20;
const OP_TYPE_INT: u32 = 21;
const OP_TYPE_VECTOR: u32 = 23;
const OP_TYPE_ARRAY: u32 = 28;
const OP_TYPE_RUNTIME_ARRAY: u32 = 29;
const OP_TYPE_STRUCT: u32 = 30;
const OP_TYPE_POINTER: u32 = 32;
const OP_TYPE_FUNCTION: u32 = 33;
const OP_CONSTANT: u32 = 43;
const OP_SPEC_CONSTANT: u32 = 50;
const OP_SPEC_CONSTANT_COMPOSITE: u32 = 51;
const OP_FUNCTION: u32 = 54;
const OP_FUNCTION_END: u32 = 56;
const OP_VARIABLE: u32 = 59;
const OP_LOAD: u32 = 61;
const OP_STORE: u32 = 62;
const OP_ACCESS_CHAIN: u32 = 65;
const OP_DECORATE: u32 = 71;
const OP_MEMBER_DECORATE: u32 = 72;
const OP_IADD: u32 = 128;
const OP_IMUL: u32 = 132;
const OP_ULESS_THAN: u32 = 176;
const OP_SELECTION_MERGE: u32 = 247;
const OP_LABEL: u32 = 248;
const OP_BRANCH: u32 = 249;
const OP_BRANCH_CONDITIONAL: u32 = 250;
const OP_RETURN: u32 = 253;
const OP_EXECUTION_MODE_ID: u32 = 331;

const CAP_SHADER: u32 = 1;
const CAP_PHYSICAL_STORAGE_BUFFER_ADDRESSES: u32 = 5347;
const ADDR_PHYSICAL_STORAGE_BUFFER_64: u32 = 5348;
const MEM_MODEL_GLSL450: u32 = 1;
const EXEC_MODEL_GL_COMPUTE: u32 = 5;
const EXEC_MODE_LOCAL_SIZE: u32 = 17;
const EXEC_MODE_LOCAL_SIZE_ID: u32 = 38;
const STORAGE_INPUT: u32 = 1;
const STORAGE_PUSH_CONSTANT: u32 = 9;
const STORAGE_PHYSICAL_STORAGE_BUFFER: u32 = 5349;
const DEC_SPEC_ID: u32 = 1;
const DEC_BLOCK: u32 = 2;
const DEC_ARRAY_STRIDE: u32 = 6;
const DEC_BUILTIN: u32 = 11;
const DEC_OFFSET: u32 = 35;
const BUILTIN_WORKGROUP_SIZE: u32 = 25;
const BUILTIN_GLOBAL_INVOCATION_ID: u32 = 28;
const MEM_OPERAND_ALIGNED: u32 = 0x2;

struct SpirvBuilder {
    version: u32,
    next_id: u32,
    words: Vec<u32>,
}

impl SpirvBuilder {
    fn new(version: u32) -> Self {
        Self {
            version,
            next_id: 1,
            words: Vec::new(),
        }
    }

    fn id(&mut self) -> u32 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn inst(&mut self, opcode: u32, operands: &[u32]) {
        let count = (operands.len() + 1) as u32;
        self.words.push((count << 16) | opcode);
        self.words.extend_from_slice(operands);
    }

    fn entry_point(&mut self, entry_id: u32, name: &str, interfaces: &[u32]) {
        let mut name_bytes = name.as_bytes().to_vec();
        name_bytes.push(0);
        let padded_len = name_bytes.len().next_multiple_of(4);
        name_bytes.resize(padded_len, 0);
        let mut operands = vec![EXEC_MODEL_GL_COMPUTE, entry_id];
        for chunk in name_bytes.as_chunks::<4>().0 {
            operands.push(u32::from_le_bytes(*chunk));
        }
        operands.extend_from_slice(interfaces);
        self.inst(OP_ENTRY_POINT, &operands);
    }

    fn finish(self) -> Vec<u8> {
        let mut full = Vec::with_capacity(5 + self.words.len());
        full.push(SPIRV_MAGIC);
        full.push(self.version);
        full.push(0);
        full.push(self.next_id);
        full.push(0);
        full.extend_from_slice(&self.words);
        let mut bytes = Vec::with_capacity(full.len() * 4);
        for word in full {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        bytes
    }
}

#[derive(Clone, Copy)]
enum AluOp {
    Add,
    Mul,
}

#[derive(Clone, Copy)]
enum LocalSizeMode {
    Fixed(u32, u32, u32),
    SpecLocalSizeId { ids: [u32; 3], defaults: [u32; 3] },
    SpecWorkgroupSize { ids: [u32; 3], defaults: [u32; 3] },
}

/// Builds a compute shader:
/// `layout(push_constant) uniform PC { uint* buf; uint count; uint operand; };`
/// `if (gid < count) buf[gid] = buf[gid] (+ or *) operand;`
fn build_u32_op_spirv(entry_name: &str, op: AluOp, local_size: LocalSizeMode) -> Vec<u8> {
    let version = match local_size {
        LocalSizeMode::SpecLocalSizeId { .. } => SPIRV_VERSION_1_6,
        LocalSizeMode::Fixed(..) | LocalSizeMode::SpecWorkgroupSize { .. } => SPIRV_VERSION_1_5,
    };
    let mut b = SpirvBuilder::new(version);

    let main_fn = b.id();
    let t_void = b.id();
    let t_bool = b.id();
    let t_u32 = b.id();
    let t_v3u32 = b.id();
    let t_rt_u32 = b.id();
    let t_buf_struct = b.id();
    let t_ptr_buf = b.id();
    let t_ptr_phys_u32 = b.id();
    let t_pc_struct = b.id();
    let t_ptr_pc = b.id();
    let t_ptr_pc_buf = b.id();
    let t_ptr_pc_u32 = b.id();
    let t_ptr_in_v3 = b.id();
    let t_ptr_in_u32 = b.id();
    let t_fn = b.id();
    let c_0 = b.id();
    let c_1 = b.id();
    let c_2 = b.id();
    let v_gid = b.id();
    let v_pc = b.id();
    let spec_ids = match local_size {
        LocalSizeMode::Fixed(..) => None,
        LocalSizeMode::SpecLocalSizeId { .. } | LocalSizeMode::SpecWorkgroupSize { .. } => {
            Some((b.id(), b.id(), b.id(), b.id()))
        }
    };

    // Capabilities & memory model.
    b.inst(OP_CAPABILITY, &[CAP_SHADER]);
    b.inst(OP_CAPABILITY, &[CAP_PHYSICAL_STORAGE_BUFFER_ADDRESSES]);
    b.inst(
        OP_MEMORY_MODEL,
        &[ADDR_PHYSICAL_STORAGE_BUFFER_64, MEM_MODEL_GLSL450],
    );

    // Entry point & execution mode.
    b.entry_point(main_fn, entry_name, &[v_gid, v_pc]);
    match local_size {
        LocalSizeMode::Fixed(x, y, z) => {
            b.inst(OP_EXECUTION_MODE, &[main_fn, EXEC_MODE_LOCAL_SIZE, x, y, z]);
        }
        LocalSizeMode::SpecLocalSizeId { .. } => {
            let (sx, sy, sz, _) = spec_ids.unwrap();
            b.inst(
                OP_EXECUTION_MODE_ID,
                &[main_fn, EXEC_MODE_LOCAL_SIZE_ID, sx, sy, sz],
            );
        }
        LocalSizeMode::SpecWorkgroupSize { .. } => {}
    }

    // Decorations.
    b.inst(OP_DECORATE, &[t_rt_u32, DEC_ARRAY_STRIDE, 4]);
    b.inst(OP_DECORATE, &[t_buf_struct, DEC_BLOCK]);
    b.inst(OP_MEMBER_DECORATE, &[t_buf_struct, 0, DEC_OFFSET, 0]);
    b.inst(OP_DECORATE, &[t_pc_struct, DEC_BLOCK]);
    b.inst(OP_MEMBER_DECORATE, &[t_pc_struct, 0, DEC_OFFSET, 0]);
    b.inst(OP_MEMBER_DECORATE, &[t_pc_struct, 1, DEC_OFFSET, 8]);
    b.inst(OP_MEMBER_DECORATE, &[t_pc_struct, 2, DEC_OFFSET, 12]);
    b.inst(
        OP_DECORATE,
        &[v_gid, DEC_BUILTIN, BUILTIN_GLOBAL_INVOCATION_ID],
    );
    match local_size {
        LocalSizeMode::Fixed(..) => {}
        LocalSizeMode::SpecLocalSizeId { ids, .. } => {
            let (sx, sy, sz, _) = spec_ids.unwrap();
            b.inst(OP_DECORATE, &[sx, DEC_SPEC_ID, ids[0]]);
            b.inst(OP_DECORATE, &[sy, DEC_SPEC_ID, ids[1]]);
            b.inst(OP_DECORATE, &[sz, DEC_SPEC_ID, ids[2]]);
        }
        LocalSizeMode::SpecWorkgroupSize { ids, .. } => {
            let (sx, sy, sz, wg) = spec_ids.unwrap();
            b.inst(OP_DECORATE, &[sx, DEC_SPEC_ID, ids[0]]);
            b.inst(OP_DECORATE, &[sy, DEC_SPEC_ID, ids[1]]);
            b.inst(OP_DECORATE, &[sz, DEC_SPEC_ID, ids[2]]);
            b.inst(OP_DECORATE, &[wg, DEC_BUILTIN, BUILTIN_WORKGROUP_SIZE]);
        }
    }

    // Types & constants.
    b.inst(OP_TYPE_VOID, &[t_void]);
    b.inst(OP_TYPE_BOOL, &[t_bool]);
    b.inst(OP_TYPE_INT, &[t_u32, 32, 0]);
    b.inst(OP_TYPE_VECTOR, &[t_v3u32, t_u32, 3]);
    b.inst(OP_TYPE_RUNTIME_ARRAY, &[t_rt_u32, t_u32]);
    b.inst(OP_TYPE_STRUCT, &[t_buf_struct, t_rt_u32]);
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_buf, STORAGE_PHYSICAL_STORAGE_BUFFER, t_buf_struct],
    );
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_phys_u32, STORAGE_PHYSICAL_STORAGE_BUFFER, t_u32],
    );
    b.inst(OP_TYPE_STRUCT, &[t_pc_struct, t_ptr_buf, t_u32, t_u32]);
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_pc, STORAGE_PUSH_CONSTANT, t_pc_struct],
    );
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_pc_buf, STORAGE_PUSH_CONSTANT, t_ptr_buf],
    );
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_pc_u32, STORAGE_PUSH_CONSTANT, t_u32],
    );
    b.inst(OP_TYPE_POINTER, &[t_ptr_in_v3, STORAGE_INPUT, t_v3u32]);
    b.inst(OP_TYPE_POINTER, &[t_ptr_in_u32, STORAGE_INPUT, t_u32]);
    b.inst(OP_TYPE_FUNCTION, &[t_fn, t_void]);
    b.inst(OP_CONSTANT, &[t_u32, c_0, 0]);
    b.inst(OP_CONSTANT, &[t_u32, c_1, 1]);
    b.inst(OP_CONSTANT, &[t_u32, c_2, 2]);

    match local_size {
        LocalSizeMode::Fixed(..) => {}
        LocalSizeMode::SpecLocalSizeId { defaults, .. } => {
            let (sx, sy, sz, _) = spec_ids.unwrap();
            b.inst(OP_SPEC_CONSTANT, &[t_u32, sx, defaults[0]]);
            b.inst(OP_SPEC_CONSTANT, &[t_u32, sy, defaults[1]]);
            b.inst(OP_SPEC_CONSTANT, &[t_u32, sz, defaults[2]]);
        }
        LocalSizeMode::SpecWorkgroupSize { defaults, .. } => {
            let (sx, sy, sz, wg) = spec_ids.unwrap();
            b.inst(OP_SPEC_CONSTANT, &[t_u32, sx, defaults[0]]);
            b.inst(OP_SPEC_CONSTANT, &[t_u32, sy, defaults[1]]);
            b.inst(OP_SPEC_CONSTANT, &[t_u32, sz, defaults[2]]);
            b.inst(OP_SPEC_CONSTANT_COMPOSITE, &[t_v3u32, wg, sx, sy, sz]);
        }
    }

    b.inst(OP_VARIABLE, &[t_ptr_in_v3, v_gid, STORAGE_INPUT]);
    b.inst(OP_VARIABLE, &[t_ptr_pc, v_pc, STORAGE_PUSH_CONSTANT]);

    // Function body.
    let lbl_entry = b.id();
    let lbl_body = b.id();
    let lbl_merge = b.id();
    let p_gid_x = b.id();
    let gid_x = b.id();
    let p_cnt = b.id();
    let cnt = b.id();
    let cond = b.id();
    let p_buf = b.id();
    let buf = b.id();
    let p_op = b.id();
    let operand = b.id();
    let p_elem = b.id();
    let old_val = b.id();
    let new_val = b.id();

    b.inst(OP_FUNCTION, &[t_void, main_fn, 0, t_fn]);
    b.inst(OP_LABEL, &[lbl_entry]);
    b.inst(OP_ACCESS_CHAIN, &[t_ptr_in_u32, p_gid_x, v_gid, c_0]);
    b.inst(OP_LOAD, &[t_u32, gid_x, p_gid_x]);
    b.inst(OP_ACCESS_CHAIN, &[t_ptr_pc_u32, p_cnt, v_pc, c_1]);
    b.inst(OP_LOAD, &[t_u32, cnt, p_cnt]);
    b.inst(OP_ULESS_THAN, &[t_bool, cond, gid_x, cnt]);
    b.inst(OP_SELECTION_MERGE, &[lbl_merge, 0]);
    b.inst(OP_BRANCH_CONDITIONAL, &[cond, lbl_body, lbl_merge]);

    b.inst(OP_LABEL, &[lbl_body]);
    b.inst(OP_ACCESS_CHAIN, &[t_ptr_pc_buf, p_buf, v_pc, c_0]);
    b.inst(OP_LOAD, &[t_ptr_buf, buf, p_buf]);
    b.inst(OP_ACCESS_CHAIN, &[t_ptr_pc_u32, p_op, v_pc, c_2]);
    b.inst(OP_LOAD, &[t_u32, operand, p_op]);
    b.inst(OP_ACCESS_CHAIN, &[t_ptr_phys_u32, p_elem, buf, c_0, gid_x]);
    b.inst(OP_LOAD, &[t_u32, old_val, p_elem, MEM_OPERAND_ALIGNED, 4]);
    let alu_opcode = match op {
        AluOp::Add => OP_IADD,
        AluOp::Mul => OP_IMUL,
    };
    b.inst(alu_opcode, &[t_u32, new_val, old_val, operand]);
    b.inst(OP_STORE, &[p_elem, new_val, MEM_OPERAND_ALIGNED, 4]);
    b.inst(OP_BRANCH, &[lbl_merge]);

    b.inst(OP_LABEL, &[lbl_merge]);
    b.inst(OP_RETURN, &[]);
    b.inst(OP_FUNCTION_END, &[]);

    b.finish()
}

/// Builds a compute shader receiving an 8-byte `PhysicalStorageBuffer` pointer in push constants
/// pointing to `{ uint* out; uint count; uint weights[weight_count]; }` and computing
/// `if (gid < count) out[gid] += weights[gid];`.
fn build_spilled_add_spirv(entry_name: &str, weight_count: u32) -> Vec<u8> {
    let mut b = SpirvBuilder::new(SPIRV_VERSION_1_5);

    let main_fn = b.id();
    let t_void = b.id();
    let t_bool = b.id();
    let t_u32 = b.id();
    let t_v3u32 = b.id();
    let t_rt_u32 = b.id();
    let t_buf_struct = b.id();
    let t_ptr_buf = b.id();
    let t_ptr_phys_u32 = b.id();
    let t_ptr_phys_ptr_buf = b.id();
    let c_weight_count = b.id();
    let t_weight_arr = b.id();
    let t_spill_struct = b.id();
    let t_ptr_spill = b.id();
    let t_pc_struct = b.id();
    let t_ptr_pc = b.id();
    let t_ptr_pc_spill = b.id();
    let t_ptr_in_v3 = b.id();
    let t_ptr_in_u32 = b.id();
    let t_fn = b.id();
    let c_0 = b.id();
    let c_1 = b.id();
    let c_2 = b.id();
    let v_gid = b.id();
    let v_pc = b.id();

    b.inst(OP_CAPABILITY, &[CAP_SHADER]);
    b.inst(OP_CAPABILITY, &[CAP_PHYSICAL_STORAGE_BUFFER_ADDRESSES]);
    b.inst(
        OP_MEMORY_MODEL,
        &[ADDR_PHYSICAL_STORAGE_BUFFER_64, MEM_MODEL_GLSL450],
    );
    b.entry_point(main_fn, entry_name, &[v_gid, v_pc]);
    b.inst(
        OP_EXECUTION_MODE,
        &[main_fn, EXEC_MODE_LOCAL_SIZE, 64, 1, 1],
    );

    b.inst(OP_DECORATE, &[t_rt_u32, DEC_ARRAY_STRIDE, 4]);
    b.inst(OP_DECORATE, &[t_buf_struct, DEC_BLOCK]);
    b.inst(OP_MEMBER_DECORATE, &[t_buf_struct, 0, DEC_OFFSET, 0]);
    b.inst(OP_DECORATE, &[t_weight_arr, DEC_ARRAY_STRIDE, 4]);
    b.inst(OP_DECORATE, &[t_spill_struct, DEC_BLOCK]);
    b.inst(OP_MEMBER_DECORATE, &[t_spill_struct, 0, DEC_OFFSET, 0]);
    b.inst(OP_MEMBER_DECORATE, &[t_spill_struct, 1, DEC_OFFSET, 8]);
    b.inst(OP_MEMBER_DECORATE, &[t_spill_struct, 2, DEC_OFFSET, 12]);
    b.inst(OP_DECORATE, &[t_pc_struct, DEC_BLOCK]);
    b.inst(OP_MEMBER_DECORATE, &[t_pc_struct, 0, DEC_OFFSET, 0]);
    b.inst(
        OP_DECORATE,
        &[v_gid, DEC_BUILTIN, BUILTIN_GLOBAL_INVOCATION_ID],
    );

    b.inst(OP_TYPE_VOID, &[t_void]);
    b.inst(OP_TYPE_BOOL, &[t_bool]);
    b.inst(OP_TYPE_INT, &[t_u32, 32, 0]);
    b.inst(OP_TYPE_VECTOR, &[t_v3u32, t_u32, 3]);
    b.inst(OP_TYPE_RUNTIME_ARRAY, &[t_rt_u32, t_u32]);
    b.inst(OP_TYPE_STRUCT, &[t_buf_struct, t_rt_u32]);
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_buf, STORAGE_PHYSICAL_STORAGE_BUFFER, t_buf_struct],
    );
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_phys_u32, STORAGE_PHYSICAL_STORAGE_BUFFER, t_u32],
    );
    b.inst(
        OP_TYPE_POINTER,
        &[
            t_ptr_phys_ptr_buf,
            STORAGE_PHYSICAL_STORAGE_BUFFER,
            t_ptr_buf,
        ],
    );
    b.inst(OP_CONSTANT, &[t_u32, c_weight_count, weight_count]);
    b.inst(OP_TYPE_ARRAY, &[t_weight_arr, t_u32, c_weight_count]);
    b.inst(
        OP_TYPE_STRUCT,
        &[t_spill_struct, t_ptr_buf, t_u32, t_weight_arr],
    );
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_spill, STORAGE_PHYSICAL_STORAGE_BUFFER, t_spill_struct],
    );
    b.inst(OP_TYPE_STRUCT, &[t_pc_struct, t_ptr_spill]);
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_pc, STORAGE_PUSH_CONSTANT, t_pc_struct],
    );
    b.inst(
        OP_TYPE_POINTER,
        &[t_ptr_pc_spill, STORAGE_PUSH_CONSTANT, t_ptr_spill],
    );
    b.inst(OP_TYPE_POINTER, &[t_ptr_in_v3, STORAGE_INPUT, t_v3u32]);
    b.inst(OP_TYPE_POINTER, &[t_ptr_in_u32, STORAGE_INPUT, t_u32]);
    b.inst(OP_TYPE_FUNCTION, &[t_fn, t_void]);
    b.inst(OP_CONSTANT, &[t_u32, c_0, 0]);
    b.inst(OP_CONSTANT, &[t_u32, c_1, 1]);
    b.inst(OP_CONSTANT, &[t_u32, c_2, 2]);
    b.inst(OP_VARIABLE, &[t_ptr_in_v3, v_gid, STORAGE_INPUT]);
    b.inst(OP_VARIABLE, &[t_ptr_pc, v_pc, STORAGE_PUSH_CONSTANT]);

    let lbl_entry = b.id();
    let lbl_body = b.id();
    let lbl_merge = b.id();
    let p_gid_x = b.id();
    let gid_x = b.id();
    let p_pc_spill = b.id();
    let spill = b.id();
    let p_cnt = b.id();
    let cnt = b.id();
    let cond = b.id();
    let p_out_buf = b.id();
    let out_buf = b.id();
    let p_w = b.id();
    let w_val = b.id();
    let p_elem = b.id();
    let old_val = b.id();
    let new_val = b.id();

    b.inst(OP_FUNCTION, &[t_void, main_fn, 0, t_fn]);
    b.inst(OP_LABEL, &[lbl_entry]);
    b.inst(OP_ACCESS_CHAIN, &[t_ptr_in_u32, p_gid_x, v_gid, c_0]);
    b.inst(OP_LOAD, &[t_u32, gid_x, p_gid_x]);
    b.inst(OP_ACCESS_CHAIN, &[t_ptr_pc_spill, p_pc_spill, v_pc, c_0]);
    b.inst(OP_LOAD, &[t_ptr_spill, spill, p_pc_spill]);
    b.inst(OP_ACCESS_CHAIN, &[t_ptr_phys_u32, p_cnt, spill, c_1]);
    b.inst(OP_LOAD, &[t_u32, cnt, p_cnt, MEM_OPERAND_ALIGNED, 4]);
    b.inst(OP_ULESS_THAN, &[t_bool, cond, gid_x, cnt]);
    b.inst(OP_SELECTION_MERGE, &[lbl_merge, 0]);
    b.inst(OP_BRANCH_CONDITIONAL, &[cond, lbl_body, lbl_merge]);

    b.inst(OP_LABEL, &[lbl_body]);
    b.inst(
        OP_ACCESS_CHAIN,
        &[t_ptr_phys_ptr_buf, p_out_buf, spill, c_0],
    );
    b.inst(
        OP_LOAD,
        &[t_ptr_buf, out_buf, p_out_buf, MEM_OPERAND_ALIGNED, 8],
    );
    b.inst(OP_ACCESS_CHAIN, &[t_ptr_phys_u32, p_w, spill, c_2, gid_x]);
    b.inst(OP_LOAD, &[t_u32, w_val, p_w, MEM_OPERAND_ALIGNED, 4]);
    b.inst(
        OP_ACCESS_CHAIN,
        &[t_ptr_phys_u32, p_elem, out_buf, c_0, gid_x],
    );
    b.inst(OP_LOAD, &[t_u32, old_val, p_elem, MEM_OPERAND_ALIGNED, 4]);
    b.inst(OP_IADD, &[t_u32, new_val, old_val, w_val]);
    b.inst(OP_STORE, &[p_elem, new_val, MEM_OPERAND_ALIGNED, 4]);
    b.inst(OP_BRANCH, &[lbl_merge]);

    b.inst(OP_LABEL, &[lbl_merge]);
    b.inst(OP_RETURN, &[]);
    b.inst(OP_FUNCTION_END, &[]);

    b.finish()
}

fn u32_slice_as_bytes(slice: &[u32]) -> &[u8] {
    // SAFETY: `u32` has no uninitialized bytes and byte alignment is 1.
    unsafe { std::slice::from_raw_parts(slice.as_ptr().cast::<u8>(), std::mem::size_of_val(slice)) }
}

fn u32_slice_as_bytes_mut(slice: &mut [u32]) -> &mut [u8] {
    // SAFETY: `u32` is plain data and every byte pattern is valid.
    unsafe {
        std::slice::from_raw_parts_mut(
            slice.as_mut_ptr().cast::<u8>(),
            std::mem::size_of_val(slice),
        )
    }
}

// ---------------------------------------------------------------------------
// Live GPU compute tests
// ---------------------------------------------------------------------------

#[test]
fn spirv_validation_from_source_refusal_and_invalid_entry_points() {
    let Some(gpu_a) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let Some(gpu_b) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };

    assert_ne!(gpu_a.raw_pipeline_cache(), vk::PipelineCache::null());
    assert_ne!(gpu_a.raw_pipeline_layout(), vk::PipelineLayout::null());
    assert!(gpu_a.max_push_constants_size() >= 128);
    assert_eq!(gpu_a.max_push_constants_size() & 3, 0);

    // Runtime shader compilation is refused.
    assert!(matches!(
        VulkanModule::from_source(
            &gpu_a,
            "#version 450\nvoid main() {}",
            &CompileOptions::default()
        ),
        Err(GpuError::Invalid(_))
    ));

    // Malformed SPIR-V images are refused before hitting Vulkan.
    assert!(matches!(
        VulkanModule::from_image(&gpu_a, &[]),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        VulkanModule::from_image(&gpu_a, &[0u8; 16]),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        VulkanModule::from_image(&gpu_a, &[0u8; 21]),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        VulkanModule::from_image(&gpu_a, &[0u8; 20]),
        Err(GpuError::Invalid(_))
    ));

    let spirv = build_u32_op_spirv("add_const", AluOp::Add, LocalSizeMode::Fixed(64, 1, 1));
    let module_a = VulkanModule::from_image(&gpu_a, &spirv).unwrap();
    assert_eq!(module_a.image_bytes(), spirv.len() as u64);
    assert_ne!(module_a.raw_shader_module(), vk::ShaderModule::null());
    assert_eq!(module_a.entry_points(), &["add_const".to_owned()]);
    assert!(Arc::ptr_eq(module_a.gpu(), &gpu_a));

    // Invalid and missing entry point names.
    assert!(matches!(module_a.kernel(""), Err(GpuError::Invalid(_))));
    assert!(matches!(
        module_a.kernel("add\0const"),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        module_a.kernel("does_not_exist"),
        Err(GpuError::NotFound(_))
    ));

    // Non-default CUDA KernelOptions are refused; default succeeds.
    assert!(matches!(
        module_a.kernel_with(
            "add_const",
            KernelOptions {
                max_dynamic_shared_bytes: 1024,
            }
        ),
        Err(GpuError::Invalid(_))
    ));
    let k_a = module_a
        .kernel_with("add_const", KernelOptions::default())
        .unwrap();
    let k_a2 = module_a.kernel("add_const").unwrap();
    assert_eq!(k_a.name(), "add_const");
    assert_ne!(k_a.id(), k_a2.id());
    assert_ne!(k_a.raw_pipeline(), vk::Pipeline::null());
    assert_eq!(k_a.raw_pipeline_layout(), gpu_a.raw_pipeline_layout());
    assert_eq!(k_a.args_mode(), VulkanArgsMode::PushConstants);
    assert_eq!(k_a.local_size(), None);
    assert!(Arc::ptr_eq(k_a.gpu(), &gpu_a));

    // Foreign-device kernel refusal and Launch validation.
    let module_b = VulkanModule::from_image(&gpu_b, &spirv).unwrap();
    let k_b = module_b.kernel("add_const").unwrap();
    let (_lanes, mut streams) = gpu_a
        .open_lanes(&["compute"], StreamOptions::default())
        .unwrap();
    let empty_args = Args::new();

    // Foreign kernel.
    assert!(matches!(
        streams[0].submit(|q| {
            // SAFETY: rejected before recording any device command.
            unsafe { q.launch(&k_b, Launch::linear(64, 64), &empty_args) }
        }),
        Err(GpuError::Invalid(_))
    ));

    // Zero grid / zero block / dynamic shared_bytes > 0.
    let invalid_launches = [
        Launch {
            grid: Dim3::new(0, 1, 1),
            block: Dim3::x(64),
            shared_bytes: 0,
            programmatic: false,
        },
        Launch {
            grid: Dim3::new(1, 0, 1),
            block: Dim3::x(64),
            shared_bytes: 0,
            programmatic: false,
        },
        Launch {
            grid: Dim3::new(1, 1, 0),
            block: Dim3::x(64),
            shared_bytes: 0,
            programmatic: false,
        },
        Launch {
            grid: Dim3::x(1),
            block: Dim3::new(0, 1, 1),
            shared_bytes: 0,
            programmatic: false,
        },
        Launch {
            grid: Dim3::x(1),
            block: Dim3::new(1, 0, 1),
            shared_bytes: 0,
            programmatic: false,
        },
        Launch {
            grid: Dim3::x(1),
            block: Dim3::new(1, 1, 0),
            shared_bytes: 0,
            programmatic: false,
        },
        Launch {
            grid: Dim3::x(1),
            block: Dim3::x(64),
            shared_bytes: 256,
            programmatic: false,
        },
        Launch {
            grid: Dim3::x(1),
            block: Dim3::x(64),
            shared_bytes: 0,
            programmatic: true,
        },
    ];
    for bad in invalid_launches {
        assert!(matches!(
            streams[0].submit(|q| {
                // SAFETY: rejected before recording any device command.
                unsafe { q.launch(&k_a, bad, &empty_args) }
            }),
            Err(GpuError::Invalid(_))
        ));
    }

    // Grid exceeding maxComputeWorkGroupCount is refused when limit < u32::MAX.
    let max_grid = gpu_a.device().properties().max_compute_work_group_count;
    if let Some(over_x) = max_grid[0].checked_add(1) {
        let over = Launch {
            grid: Dim3::new(over_x, 1, 1),
            block: Dim3::x(64),
            shared_bytes: 0,
            programmatic: false,
        };
        assert!(matches!(
            streams[0].submit(|q| {
                // SAFETY: rejected before recording any device command.
                unsafe { q.launch(&k_a, over, &empty_args) }
            }),
            Err(GpuError::Invalid(_))
        ));
    }
    if let Some(over_y) = max_grid[1].checked_add(1) {
        let over = Launch {
            grid: Dim3::new(1, over_y, 1),
            block: Dim3::x(64),
            shared_bytes: 0,
            programmatic: false,
        };
        assert!(matches!(
            streams[0].submit(|q| {
                // SAFETY: rejected before recording any device command.
                unsafe { q.launch(&k_a, over, &empty_args) }
            }),
            Err(GpuError::Invalid(_))
        ));
    }
    assert_eq!(streams[0].shared().issued(), 0);
}

#[test]
fn compute_dispatch_push_constants_and_bda_round_trip() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();

    const N: usize = 257;
    let byte_len = N * size_of::<u32>();
    let block = dev_mem.alloc(byte_len as u64).unwrap();

    let spirv = build_u32_op_spirv("add_const", AluOp::Add, LocalSizeMode::Fixed(64, 1, 1));
    let module = VulkanModule::from_image(&gpu, &spirv).unwrap();
    let kernel = module.kernel("add_const").unwrap();

    let (lanes, mut streams) = gpu
        .open_lanes(&["compute"], StreamOptions::default())
        .unwrap();

    let input: Vec<u32> = (0..N as u32).map(|i| i * 3 + 11).collect();
    let mut output = vec![0u32; N];
    let args = Args::new().device(block.addr).arg(N as u32).arg(42u32);

    streams[0]
        .submit(|q| {
            // SAFETY: `input` and `output` stay live across submission/retirement; `block` is live.
            unsafe {
                q.copy_to_device(block.addr, u32_slice_as_bytes(&input).as_ptr(), byte_len)?;
                q.memory_barrier(MemoryBarrier::transfer_to_compute())?;
                q.launch(&kernel, Launch::linear(N as u32, 64), &args)?;
                q.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut output).as_mut_ptr(),
                    block.addr,
                    byte_len,
                )?;
            }
            Ok(())
        })
        .unwrap();
    let m1 = streams[0].mark().unwrap();
    wait_until("push-constant add_const round trip", || lanes.reached(m1));
    for (i, (&got, &orig)) in output.iter().zip(&input).enumerate() {
        assert_eq!(got, orig + 42, "mismatch at index {i}");
    }

    // Non-4-byte-multiple Args (u64 + u32 + u8 = 13 bytes) from a dirty reused Args buffer:
    // bytes 13..16 MUST be zero-padded by `launch` so the shader reads `u32::from(delta_u8)`.
    let mut odd_args = Args::new().arg([u64::MAX; 4]);
    odd_args.clear();
    odd_args.push_device(block.addr).push(N as u32).push(7u8);
    assert_eq!(odd_args.bytes().len(), 13);

    let mut output_odd = vec![0u32; N];
    let shared = open_shared_lanes(&gpu, &[("shared", StreamOptions::default())]).unwrap();
    let lane = shared.pool.lane(LaneId(0)).unwrap();
    let ((), m2) = lane
        .submit_marked(|q| {
            // SAFETY: `block` and `output_odd` remain live until `m2` is reached.
            unsafe {
                q.launch(&kernel, Launch::linear(N as u32, 64), &odd_args)?;
                q.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut output_odd).as_mut_ptr(),
                    block.addr,
                    byte_len,
                )?;
            }
            Ok(())
        })
        .unwrap();
    wait_until("non-4-byte-multiple Args zero-padded dispatch", || {
        shared.pool.reached(m2)
    });
    for (i, (&got, &orig)) in output_odd.iter().zip(&input).enumerate() {
        assert_eq!(
            got,
            orig + 42 + 7,
            "zero-padding mismatch at index {i} (got {got:#x})"
        );
    }

    // SAFETY: all GPU work referencing `block` has retired.
    unsafe { dev_mem.free(block) };
}

#[test]
fn non_serializing_parallel_dispatches_and_explicit_compute_barrier() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();

    const N: usize = 512;
    let byte_len = N * size_of::<u32>();
    let buf_a = dev_mem.alloc(byte_len as u64).unwrap();
    let buf_b = dev_mem.alloc(byte_len as u64).unwrap();
    let buf_c = dev_mem.alloc(byte_len as u64).unwrap();

    let add_spirv = build_u32_op_spirv("add_const", AluOp::Add, LocalSizeMode::Fixed(64, 1, 1));
    let mul_spirv = build_u32_op_spirv("mul_const", AluOp::Mul, LocalSizeMode::Fixed(64, 1, 1));
    let add_mod = VulkanModule::from_image(&gpu, &add_spirv).unwrap();
    let mul_mod = VulkanModule::from_image(&gpu, &mul_spirv).unwrap();
    let add_k = add_mod.kernel("add_const").unwrap();
    let mul_k = mul_mod.kernel("mul_const").unwrap();

    let (lanes, mut streams) = gpu
        .open_lanes(&["compute"], StreamOptions::default())
        .unwrap();

    let in_a: Vec<u32> = (0..N as u32).map(|i| i + 1).collect();
    let in_b: Vec<u32> = (0..N as u32).map(|i| i * 2 + 10).collect();
    let in_c: Vec<u32> = (0..N as u32).map(|i| i + 100).collect();
    let mut out_a = vec![0u32; N];
    let mut out_b = vec![0u32; N];
    let mut out_c = vec![0u32; N];

    let args_a_add7 = Args::new().device(buf_a.addr).arg(N as u32).arg(7u32);
    let args_a_mul3 = Args::new().device(buf_a.addr).arg(N as u32).arg(3u32);
    let args_a_add5 = Args::new().device(buf_a.addr).arg(N as u32).arg(5u32);
    let args_b_add13 = Args::new().device(buf_b.addr).arg(N as u32).arg(13u32);
    let args_c_add9 = Args::new().device(buf_c.addr).arg(N as u32).arg(9u32);

    streams[0]
        .submit(|q| {
            // SAFETY: all device blocks and host buffers stay live until `done` is reached.
            unsafe {
                q.copy_to_device(buf_a.addr, u32_slice_as_bytes(&in_a).as_ptr(), byte_len)?;
                q.copy_to_device(buf_b.addr, u32_slice_as_bytes(&in_b).as_ptr(), byte_len)?;
                q.copy_to_device(buf_c.addr, u32_slice_as_bytes(&in_c).as_ptr(), byte_len)?;
                q.memory_barrier(MemoryBarrier::transfer_to_compute())?;

                // 1. Two independent dispatches of the same kernel back-to-back with ZERO barrier
                //    between them (also exercises pipeline-bind deduplication).
                q.launch(&add_k, Launch::linear(N as u32, 64), &args_a_add7)?;
                q.launch(&add_k, Launch::linear(N as u32, 64), &args_b_add13)?;

                // 2. Lend raw_stream and bind `mul_k` externally; the subsequent `add_k` launch
                //    MUST re-bind `add_k` (not erroneously execute `mul_k` on `buf_c`).
                {
                    let raw = q.raw_stream().expect("active command buffer");
                    gpu.raw_device().cmd_bind_pipeline(
                        raw.as_raw(),
                        vk::PipelineBindPoint::COMPUTE,
                        mul_k.raw_pipeline(),
                    );
                }
                q.launch(&add_k, Launch::linear(N as u32, 64), &args_c_add9)?;

                // 3. Chained dependent dispatches on `buf_a`: ((x + 7) * 3) + 5 with explicit
                //    compute_to_compute and full barriers.
                q.memory_barrier(MemoryBarrier::compute_to_compute())?;
                q.launch(&mul_k, Launch::linear(N as u32, 64), &args_a_mul3)?;
                q.barrier()?;
                q.launch(&add_k, Launch::linear(N as u32, 64), &args_a_add5)?;

                q.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut out_a).as_mut_ptr(),
                    buf_a.addr,
                    byte_len,
                )?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut out_b).as_mut_ptr(),
                    buf_b.addr,
                    byte_len,
                )?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut out_c).as_mut_ptr(),
                    buf_c.addr,
                    byte_len,
                )?;
            }
            Ok(())
        })
        .unwrap();
    let done = streams[0].mark().unwrap();
    wait_until("parallel and chained dispatches", || lanes.reached(done));

    for i in 0..N {
        assert_eq!(out_a[i], (in_a[i] + 7) * 3 + 5, "chained buf_a[{i}]");
        assert_eq!(out_b[i], in_b[i] + 13, "independent buf_b[{i}]");
        assert_eq!(
            out_c[i],
            in_c[i] + 9,
            "post-raw_stream re-bound buf_c[{i}] (would be *9 if bind cache was not invalidated)"
        );
    }

    // SAFETY: all GPU work referencing `buf_a`, `buf_b`, and `buf_c` has retired.
    unsafe {
        dev_mem.free(buf_a);
        dev_mem.free(buf_b);
        dev_mem.free(buf_c);
    }
}

#[test]
fn specialization_constants_local_size_id_dispatch() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();

    let mode = if gpu.device().properties().features.maintenance4 {
        LocalSizeMode::SpecLocalSizeId {
            ids: [0, 1, 2],
            defaults: [1, 1, 1],
        }
    } else {
        LocalSizeMode::SpecWorkgroupSize {
            ids: [0, 1, 2],
            defaults: [1, 1, 1],
        }
    };
    let spirv = build_u32_op_spirv("spec_add", AluOp::Add, mode);
    let module = VulkanModule::from_image(&gpu, &spirv).unwrap();

    const LOCAL_X: u32 = 32;
    const N: usize = 128;
    let byte_len = N * size_of::<u32>();
    let block = dev_mem.alloc(byte_len as u64).unwrap();

    let k_opts = VulkanKernelOptions::default()
        .with_local_size(Dim3::new(LOCAL_X, 1, 1))
        .with_local_size_spec_ids(0, 1, 2);
    let kernel = module.kernel_vulkan("spec_add", &k_opts).unwrap();
    assert_eq!(kernel.local_size(), Some(Dim3::new(LOCAL_X, 1, 1)));

    let (lanes, mut streams) = gpu
        .open_lanes(&["compute"], StreamOptions::default())
        .unwrap();

    let input: Vec<u32> = (0..N as u32).map(|i| i * 5 + 3).collect();
    let mut output = vec![0u32; N];
    let args = Args::new().device(block.addr).arg(N as u32).arg(19u32);

    // Mismatched Launch::block is refused with Err(GpuError::Invalid) naming both sizes.
    let mismatch_err = streams[0]
        .submit(|q| {
            // SAFETY: rejected before recording any device command.
            unsafe {
                q.launch(
                    &kernel,
                    Launch {
                        grid: Dim3::x(4),
                        block: Dim3::x(64),
                        shared_bytes: 0,
                        programmatic: false,
                    },
                    &args,
                )
            }
        })
        .unwrap_err();
    match mismatch_err {
        GpuError::Invalid(msg) => {
            assert!(
                msg.contains("64") && msg.contains("32"),
                "error should name both Launch::block and expected local_size: {msg}"
            );
        }
        other => panic!("expected GpuError::Invalid, got {other:?}"),
    }

    // Matching block size dispatches 4 groups of 32 threads = 128 invocations (with unspecialized
    // default (1, 1, 1) only 4 elements would be updated).
    streams[0]
        .submit(|q| {
            // SAFETY: `input`, `output`, and `block` remain live until `done` is reached.
            unsafe {
                q.copy_to_device(block.addr, u32_slice_as_bytes(&input).as_ptr(), byte_len)?;
                q.memory_barrier(MemoryBarrier::transfer_to_compute())?;
                q.launch(&kernel, Launch::linear(N as u32, LOCAL_X), &args)?;
                q.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut output).as_mut_ptr(),
                    block.addr,
                    byte_len,
                )?;
            }
            Ok(())
        })
        .unwrap();
    let done = streams[0].mark().unwrap();
    wait_until("specialized LocalSizeId dispatch", || lanes.reached(done));

    for (i, (&got, &orig)) in output.iter().zip(&input).enumerate() {
        assert_eq!(got, orig + 19, "specialized mismatch at index {i}");
    }

    // SAFETY: all GPU work referencing `block` has retired.
    unsafe { dev_mem.free(block) };
}

#[test]
fn oversized_args_refusal_and_staging_ring_spill_dispatch() {
    let gpu_opts = VulkanGpuOptions::default().with_default_staging_options(
        StagingRingOptions::default()
            .with_chunk_bytes(4096)
            .with_chunk_count(2)
            .with_device_address(true),
    );
    let Some(gpu) = open_gpu(&gpu_opts) else {
        return;
    };

    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();

    // Choose enough u32 weights so `12 + weight_count * 4 > max_push_constants_size` (and <= 4096).
    let max_push = gpu.max_push_constants_size();
    let weight_count = (max_push / 4) + 16;
    assert!(12 + weight_count * 4 <= 4096);
    let byte_len = (weight_count as usize) * size_of::<u32>();
    let block = dev_mem.alloc(byte_len as u64).unwrap();

    let spirv = build_spilled_add_spirv("spilled_add", weight_count);
    let module = VulkanModule::from_image(&gpu, &spirv).unwrap();
    let strict_kernel = module.kernel("spilled_add").unwrap();
    let spill_kernel = module
        .kernel_vulkan(
            "spilled_add",
            &VulkanKernelOptions::default().with_args_mode(VulkanArgsMode::IndirectBuffer),
        )
        .unwrap();
    assert_eq!(spill_kernel.args_mode(), VulkanArgsMode::IndirectBuffer);

    let weights: Vec<u32> = (0..weight_count).map(|i| i * 7 + 3).collect();
    let mut oversized_args = Args::new().device(block.addr).arg(weight_count);
    for &w in &weights {
        oversized_args.push(w);
    }
    assert!(oversized_args.bytes().len() > max_push as usize);

    let (lanes, mut streams) = gpu
        .open_lanes(&["compute"], StreamOptions::default())
        .unwrap();

    // 1. Default PushConstants mode refuses oversized Args with GpuError::Args.
    let err = streams[0]
        .submit(|q| {
            // SAFETY: rejected before recording any device command.
            unsafe {
                q.launch(
                    &strict_kernel,
                    Launch::linear(weight_count, 64),
                    &oversized_args,
                )
            }
        })
        .unwrap_err();
    assert!(
        matches!(err, GpuError::Args(_)),
        "expected GpuError::Args, got {err:?}"
    );

    // 2. IndirectBuffer ALWAYS passes arguments through a StagingRing device-address chunk
    //    regardless of `max_push_constants_size`, working identically for BOTH small (<= max_push)
    //    and large (> max_push) arguments with a fixed indirect-pointer SPIR-V shader.
    let small_spirv = build_spilled_add_spirv("small_indirect", 4);
    let small_mod = VulkanModule::from_image(&gpu, &small_spirv).unwrap();
    let small_indirect_k = small_mod
        .kernel_vulkan(
            "small_indirect",
            &VulkanKernelOptions::default().with_args_mode(VulkanArgsMode::IndirectBuffer),
        )
        .unwrap();
    let small_weights = [10u32, 20, 30, 40];
    let mut small_args = Args::new().device(block.addr).arg(4u32);
    for &w in &small_weights {
        small_args.push(w);
    }
    assert!(small_args.bytes().len() <= max_push as usize);

    let input: Vec<u32> = (0..weight_count).map(|i| i * 11 + 5).collect();
    let mut small_out = vec![0u32; 4];
    streams[0]
        .submit(|q| {
            // SAFETY: `input` and `block` stay live until `m_up0` is reached.
            unsafe {
                q.copy_to_device(block.addr, u32_slice_as_bytes(&input).as_ptr(), byte_len)?;
                q.memory_barrier(MemoryBarrier::transfer_to_compute())
            }
        })
        .unwrap();
    let m_up0 = streams[0].mark().unwrap();
    wait_until("upload before small indirect dispatch", || {
        lanes.reached(m_up0)
    });

    streams[0]
        .submit(|q| {
            // SAFETY: `small_out` and `block` stay live until `m_small` is reached.
            unsafe {
                q.launch(&small_indirect_k, Launch::linear(4, 64), &small_args)?;
                q.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut small_out).as_mut_ptr(),
                    block.addr,
                    4 * size_of::<u32>(),
                )?;
            }
            Ok(())
        })
        .unwrap();
    let m_small = streams[0].mark().unwrap();
    wait_until("small IndirectBuffer dispatch round trip", || {
        lanes.reached(m_small)
    });
    for i in 0..4 {
        assert_eq!(
            small_out[i],
            input[i] + small_weights[i],
            "small IndirectBuffer mismatch at {i}"
        );
    }

    // Re-upload `input` and run oversized (> max_push_constants_size) IndirectBuffer dispatch.
    let mut output = vec![0u32; weight_count as usize];
    streams[0]
        .submit(|q| {
            // SAFETY: `input` and `block` stay live until `m_up` is reached.
            unsafe {
                q.copy_to_device(block.addr, u32_slice_as_bytes(&input).as_ptr(), byte_len)?;
                q.memory_barrier(MemoryBarrier::transfer_to_compute())
            }
        })
        .unwrap();
    let m_up = streams[0].mark().unwrap();
    wait_until("upload before spill dispatch", || lanes.reached(m_up));

    streams[0]
        .submit(|q| {
            // SAFETY: `output` and `block` stay live until `m1` is reached.
            unsafe {
                q.launch(
                    &spill_kernel,
                    Launch::linear(weight_count, 64),
                    &oversized_args,
                )?;
                q.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut output).as_mut_ptr(),
                    block.addr,
                    byte_len,
                )?;
            }
            Ok(())
        })
        .unwrap();
    let m1 = streams[0].mark().unwrap();
    wait_until("spilled Args dispatch round trip", || lanes.reached(m1));
    for i in 0..(weight_count as usize) {
        assert_eq!(output[i], input[i] + weights[i], "spill mismatch at {i}");
    }

    // 3. Exhausting the 2-chunk staging ring within one submission returns GpuError::Busy and
    //    rolls back cleanly so a subsequent launch succeeds.
    let busy_err = streams[0]
        .submit(|q| {
            // SAFETY: 3rd spill launch exhausts the 2-chunk ring and rolls back the whole submission.
            unsafe {
                q.launch(
                    &spill_kernel,
                    Launch::linear(weight_count, 64),
                    &oversized_args,
                )?;
                q.launch(
                    &spill_kernel,
                    Launch::linear(weight_count, 64),
                    &oversized_args,
                )?;
                q.launch(
                    &spill_kernel,
                    Launch::linear(weight_count, 64),
                    &oversized_args,
                )?;
            }
            Ok(())
        })
        .unwrap_err();
    assert_eq!(busy_err, GpuError::Busy);

    // Recovery after rollback: another spill dispatch works cleanly.
    let mut output_after = vec![0u32; weight_count as usize];
    streams[0]
        .submit(|q| {
            // SAFETY: `block` and `output_after` stay live until `m2` is reached.
            unsafe {
                q.launch(
                    &spill_kernel,
                    Launch::linear(weight_count, 64),
                    &oversized_args,
                )?;
                q.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut output_after).as_mut_ptr(),
                    block.addr,
                    byte_len,
                )?;
            }
            Ok(())
        })
        .unwrap();
    let m2 = streams[0].mark().unwrap();
    wait_until("post-Busy spill recovery", || lanes.reached(m2));
    for i in 0..(weight_count as usize) {
        assert_eq!(
            output_after[i],
            input[i] + 2 * weights[i],
            "post-Busy spill mismatch at {i}"
        );
    }

    // 4. Staging ring without device address or misaligned chunk_bytes refuses with Invalid;
    //    args larger than chunk_bytes refuses with GpuError::Args.
    let no_addr_gpu = open_gpu(
        &VulkanGpuOptions::default().with_default_staging_options(
            StagingRingOptions::default()
                .with_chunk_bytes(4096)
                .with_chunk_count(2)
                .with_device_address(false),
        ),
    )
    .unwrap();
    let no_addr_mod = VulkanModule::from_image(&no_addr_gpu, &spirv).unwrap();
    let no_addr_k = no_addr_mod
        .kernel_vulkan(
            "spilled_add",
            &VulkanKernelOptions::default().with_args_mode(VulkanArgsMode::IndirectBuffer),
        )
        .unwrap();
    let (_no_addr_lanes, mut no_addr_streams) = no_addr_gpu
        .open_lanes(&["c"], StreamOptions::default())
        .unwrap();
    assert!(matches!(
        no_addr_streams[0].submit(|q| {
            // SAFETY: rejected before recording any device command.
            unsafe {
                q.launch(
                    &no_addr_k,
                    Launch::linear(weight_count, 64),
                    &oversized_args,
                )
            }
        }),
        Err(GpuError::Invalid(_))
    ));

    let unaligned_chunk_gpu = open_gpu(
        &VulkanGpuOptions::default().with_default_staging_options(
            StagingRingOptions::default()
                .with_chunk_bytes(4092)
                .with_chunk_count(2)
                .with_device_address(true),
        ),
    )
    .unwrap();
    let unaligned_mod = VulkanModule::from_image(&unaligned_chunk_gpu, &spirv).unwrap();
    let unaligned_k = unaligned_mod
        .kernel_vulkan(
            "spilled_add",
            &VulkanKernelOptions::default().with_args_mode(VulkanArgsMode::IndirectBuffer),
        )
        .unwrap();
    let (_unaligned_lanes, mut unaligned_streams) = unaligned_chunk_gpu
        .open_lanes(&["c"], StreamOptions::default())
        .unwrap();
    assert!(matches!(
        unaligned_streams[0].submit(|q| {
            // SAFETY: rejected before recording any device command.
            unsafe {
                q.launch(
                    &unaligned_k,
                    Launch::linear(weight_count, 64),
                    &oversized_args,
                )
            }
        }),
        Err(GpuError::Invalid(_))
    ));

    let tiny_chunk_gpu = open_gpu(
        &VulkanGpuOptions::default().with_default_staging_options(
            StagingRingOptions::default()
                .with_chunk_bytes(128)
                .with_chunk_count(2)
                .with_device_address(true),
        ),
    )
    .unwrap();
    let tiny_chunk_mod = VulkanModule::from_image(&tiny_chunk_gpu, &spirv).unwrap();
    let tiny_chunk_k = tiny_chunk_mod
        .kernel_vulkan(
            "spilled_add",
            &VulkanKernelOptions::default().with_args_mode(VulkanArgsMode::IndirectBuffer),
        )
        .unwrap();
    let (_tiny_lanes, mut tiny_streams) = tiny_chunk_gpu
        .open_lanes(&["c"], StreamOptions::default())
        .unwrap();
    assert!(matches!(
        tiny_streams[0].submit(|q| {
            // SAFETY: rejected before recording any device command.
            unsafe {
                q.launch(
                    &tiny_chunk_k,
                    Launch::linear(weight_count, 64),
                    &oversized_args,
                )
            }
        }),
        Err(GpuError::Args(_))
    ));

    // SAFETY: all GPU work referencing `block` has retired.
    unsafe { dev_mem.free(block) };
}

#[test]
fn kernel_and_module_drop_while_dispatch_in_flight_is_safe() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(4 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();

    const N: usize = 65_536;
    let byte_len = N * size_of::<u32>();
    let block = dev_mem.alloc(byte_len as u64).unwrap();

    let spirv = build_u32_op_spirv("add_const", AluOp::Add, LocalSizeMode::Fixed(64, 1, 1));
    let module = VulkanModule::from_image(&gpu, &spirv).unwrap();
    let kernel = module.kernel("add_const").unwrap();

    let shared = open_shared_lanes(&gpu, &[("compute", StreamOptions::default())]).unwrap();
    let lane = shared.pool.lane(LaneId(0)).unwrap();

    let input: Vec<u32> = (0..N as u32)
        .map(|i| i.wrapping_mul(17).wrapping_add(3))
        .collect();
    let mut output = vec![0u32; N];
    let args = Args::new().device(block.addr).arg(N as u32).arg(5u32);

    let ((), marker) = lane
        .submit_marked(|q| {
            // SAFETY: `input`, `output`, and `block` stay live until `marker` is reached.
            unsafe {
                q.copy_to_device(block.addr, u32_slice_as_bytes(&input).as_ptr(), byte_len)?;
                q.memory_barrier(MemoryBarrier::transfer_to_compute())?;
                for _ in 0..8 {
                    q.launch(&kernel, Launch::linear(N as u32, 64), &args)?;
                    q.memory_barrier(MemoryBarrier::compute_to_compute())?;
                }
                q.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut output).as_mut_ptr(),
                    block.addr,
                    byte_len,
                )?;
            }
            Ok(())
        })
        .unwrap();

    // Immediately drop both `VulkanKernel` and `VulkanModule` while the GPU submission is still
    // in flight; `InFlightCmd` keeps the underlying `VkPipeline` alive until `marker` retires.
    drop(kernel);
    drop(module);

    wait_until(
        "in-flight dispatch retires after kernel/module drop",
        || {
            gpu.poll_retirements();
            shared.pool.reached(marker)
        },
    );

    for (i, (&got, &orig)) in output.iter().zip(&input).enumerate() {
        assert_eq!(got, orig.wrapping_add(40), "mismatch at index {i}");
    }

    // Also test dropping the last `Arc<VulkanQueue>` itself (by dropping both `streams2` and
    // `lanes2` immediately after arming a `RetireSlot`) so `VulkanQueue::drop` runs while the
    // dispatch is still in flight and moves the retained `PipelineHandle` into `DeferredDestroy`.
    let module2 = VulkanModule::from_image(&gpu, &spirv).unwrap();
    let kernel2 = module2.kernel("add_const").unwrap();
    let (lanes2, mut streams2) = gpu
        .open_lanes(&["ephemeral"], StreamOptions::default())
        .unwrap();
    let mut output2 = vec![0u32; N];
    streams2[0]
        .submit(|q| {
            // SAFETY: `block` and `output2` stay live until `slot2` arrives via `poll_retirements`.
            unsafe {
                for _ in 0..8 {
                    q.launch(&kernel2, Launch::linear(N as u32, 64), &args)?;
                    q.memory_barrier(MemoryBarrier::compute_to_compute())?;
                }
                q.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                q.copy_to_host(
                    u32_slice_as_bytes_mut(&mut output2).as_mut_ptr(),
                    block.addr,
                    byte_len,
                )?;
            }
            Ok(())
        })
        .unwrap();
    let slot2 = Arc::new(RetireSlot::new());
    let _ = streams2[0].arm_retirement_into(&slot2).unwrap();
    // Drop every handle to the kernel, module, stream, AND lane pool before polling so
    // `VulkanQueue::drop` executes immediately and defers command-pool + pipeline destruction.
    drop(kernel2);
    drop(module2);
    drop(streams2);
    drop(lanes2);
    wait_until(
        "deferred-destroy lane retires after kernel/module/stream/pool drop",
        || {
            gpu.poll_retirements();
            slot2.arrived()
        },
    );
    assert_eq!(slot2.status(), Some(0));
    for (i, (&got, &orig)) in output2.iter().zip(&input).enumerate() {
        assert_eq!(
            got,
            orig.wrapping_add(80),
            "deferred-drop mismatch at index {i}"
        );
    }
    // Final sweep guarantees deferred entries are drained before `VulkanGpu` drops.
    gpu.poll_retirements();

    // SAFETY: all GPU work referencing `block` has retired.
    unsafe { dev_mem.free(block) };
}
