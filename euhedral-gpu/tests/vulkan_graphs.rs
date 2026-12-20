//! Live-device integration tests for Vulkan pre-recorded command-buffer graphs, multi-stream
//! `Sequence::order` fork-and-join, pooled concurrent replays, `update`/`unchanged`/`rerecord`,
//! `GraphCache` / `SharedGraphCache` (LRU and LFU), non-blocking in-flight drop teardown, and
//! refusal contracts (skipped, passing, when no Vulkan loader, ICD, or Vulkan 1.2+ device is
//! present unless `EUHEDRAL_VULKAN_REQUIRED` is set).
#![cfg(feature = "vulkan")]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "integration test fixtures use bounded hang guards and drop-tracking counters"
)]

use std::cell::{Cell, UnsafeCell};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use euhedral_gpu::vulkan::{
    MemoryBarrier, SPIRV_MAGIC, VulkanArgsMode, VulkanGpu, VulkanGpuOptions, VulkanKernel,
    VulkanKernelOptions, VulkanModule, VulkanQueue, VulkanStream, vk,
};
use euhedral_gpu::{
    Args, Enqueue, Gpu, GpuError, Graph, GraphBody, GraphCache, GraphHold, Lane, LaneEnqueue,
    LaneStream, Launch, LfuEviction, Module, Ran, Rerecorded, Sequence, SharedGraphCache, Stream,
    StreamOptions, open_shared_lanes,
};
use euhedral_graph::{LaneId, Marker, QueueId, RetireSlot, Timeline};
use euhedral_memory::vulkan::{
    VulkanDevice, VulkanDeviceMemory, VulkanDeviceOptions, VulkanError, VulkanMemoryOptions,
    VulkanPinnedHost,
};
use euhedral_memory::{Backend, LocationId};

const HANG_GUARD: Duration = Duration::from_secs(15);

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
// Minimal self-contained SPIR-V 1.5 compute shader builders
// ---------------------------------------------------------------------------

const SPIRV_VERSION_1_5: u32 = 0x0001_0500;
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

const CAP_SHADER: u32 = 1;
const CAP_PHYSICAL_STORAGE_BUFFER_ADDRESSES: u32 = 5347;
const ADDR_PHYSICAL_STORAGE_BUFFER_64: u32 = 5348;
const MEM_MODEL_GLSL450: u32 = 1;
const EXEC_MODEL_GL_COMPUTE: u32 = 5;
const EXEC_MODE_LOCAL_SIZE: u32 = 17;
const STORAGE_INPUT: u32 = 1;
const STORAGE_PUSH_CONSTANT: u32 = 9;
const STORAGE_PHYSICAL_STORAGE_BUFFER: u32 = 5349;
const DEC_BLOCK: u32 = 2;
const DEC_ARRAY_STRIDE: u32 = 6;
const DEC_BUILTIN: u32 = 11;
const DEC_OFFSET: u32 = 35;
const BUILTIN_GLOBAL_INVOCATION_ID: u32 = 28;
const MEM_OPERAND_ALIGNED: u32 = 0x2;

struct SpirvBuilder {
    next_id: u32,
    words: Vec<u32>,
}

impl SpirvBuilder {
    fn new() -> Self {
        Self {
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
        full.push(SPIRV_VERSION_1_5);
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

/// Push-constant compute shader:
/// `layout(push_constant) uniform PC { uint* buf; uint count; uint operand; };`
/// `if (gid < count) buf[gid] = buf[gid] (+ or *) operand;`
fn build_u32_op_spirv(entry_name: &str, op: AluOp) -> Vec<u8> {
    let mut b = SpirvBuilder::new();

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
    b.inst(OP_DECORATE, &[t_pc_struct, DEC_BLOCK]);
    b.inst(OP_MEMBER_DECORATE, &[t_pc_struct, 0, DEC_OFFSET, 0]);
    b.inst(OP_MEMBER_DECORATE, &[t_pc_struct, 1, DEC_OFFSET, 8]);
    b.inst(OP_MEMBER_DECORATE, &[t_pc_struct, 2, DEC_OFFSET, 12]);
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
    b.inst(OP_VARIABLE, &[t_ptr_in_v3, v_gid, STORAGE_INPUT]);
    b.inst(OP_VARIABLE, &[t_ptr_pc, v_pc, STORAGE_PUSH_CONSTANT]);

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

/// Indirect-buffer compute shader receiving an 8-byte `PhysicalStorageBuffer` pointer in push
/// constants pointing to `{ uint* out; uint count; uint weights[weight_count]; }` and computing
/// `if (gid < count) out[gid] += weights[gid];`.
fn build_spilled_add_spirv(entry_name: &str, weight_count: u32) -> Vec<u8> {
    let mut b = SpirvBuilder::new();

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

fn u32_as_bytes_mut(slice: &mut [u32]) -> &mut [u8] {
    // SAFETY: `u32` is plain data and every byte pattern is valid.
    unsafe {
        std::slice::from_raw_parts_mut(
            slice.as_mut_ptr().cast::<u8>(),
            std::mem::size_of_val(slice),
        )
    }
}

struct DropCounter(Arc<AtomicUsize>);

impl Drop for DropCounter {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::AcqRel);
    }
}

fn settle_stream(gpu: &VulkanGpu, pool: &euhedral_graph::LanePool, stream: &mut VulkanStream) {
    let m = stream.mark().unwrap();
    wait_until("stream marker reaches completion", || {
        gpu.poll_retirements();
        pool.reached(m)
    });
}

fn settle_lane(gpu: &VulkanGpu, lane: &VulkanQueue) {
    let m = lane.mark().unwrap();
    wait_until("lane marker reaches completion", || {
        gpu.poll_retirements();
        lane.completed() >= m.value
    });
}

// ---------------------------------------------------------------------------
// Test 1: Single-stream record, replay, pooled back-to-back replays,
// pinned + unpinned transfers, memset, explicit barrier, IndirectBuffer args
// ---------------------------------------------------------------------------

#[test]
fn single_stream_record_replay_and_back_to_back_pooled_replays() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();
    let pinned_mem = VulkanPinnedHost::new(gpu.device().clone(), LocationId(1), mem_opts).unwrap();

    const N: usize = 64;
    const BYTES: usize = N * 4;

    let add_mod = VulkanModule::from_image(&gpu, &build_u32_op_spirv("add_k", AluOp::Add)).unwrap();
    let add_k = add_mod.kernel("add_k").unwrap();

    let spilled_mod =
        VulkanModule::from_image(&gpu, &build_spilled_add_spirv("spilled_add", N as u32)).unwrap();
    let spilled_k = spilled_mod
        .kernel_vulkan(
            "spilled_add",
            &VulkanKernelOptions::default().with_args_mode(VulkanArgsMode::IndirectBuffer),
        )
        .unwrap();

    let (pool, mut streams) = gpu
        .open_lanes(&["compute"], StreamOptions::default())
        .unwrap();

    let dev_buf = dev_mem.alloc(BYTES as u64).unwrap();
    let dev_scratch = dev_mem.alloc(BYTES as u64).unwrap();
    let pinned_in = pinned_mem.alloc(BYTES as u64).unwrap();
    let pinned_out = pinned_mem.alloc(BYTES as u64).unwrap();

    // Populate pinned input: [1, 2, ..., 64].
    // SAFETY: `pinned_in` is a persistently mapped host block of `BYTES` bytes exclusively owned here.
    unsafe {
        let slice = std::slice::from_raw_parts_mut(pinned_in.addr as *mut u32, N);
        for (i, w) in slice.iter_mut().enumerate() {
            *w = (i as u32) + 1;
        }
    }

    // Unpinned host input (16 bytes -> 4 u32s, mutated in place across replays to verify
    // `refresh_htod_staging`) and unpinned host output (64 u32s).
    let unpinned_in: Box<UnsafeCell<[u32; 4]>> = Box::new(UnsafeCell::new([100, 200, 300, 400]));
    let unpinned_in_ptr = unpinned_in.get().cast::<u8>() as *const u8;
    let mut unpinned_out: Box<[u32; N]> = Box::new([0u32; N]);
    let unpinned_out_ptr = u32_as_bytes_mut(&mut *unpinned_out).as_mut_ptr();

    let mut spilled_args = Args::new().device(dev_buf.addr).arg(N as u32);
    for i in 0..N as u32 {
        spilled_args = spilled_args.arg(i * 2);
    }
    let add_args = Args::new().device(dev_buf.addr).arg(N as u32).arg(5u32);
    let geom = Launch::linear(N as u32, 64);

    // Record once (which also runs once for real):
    // 1. memset dev_scratch to 0x00, transfer-to-transfer barrier, copy pinned_in -> dev_buf and
    //    unpinned_in -> dev_scratch[0..16]
    // 2. barrier
    // 3. add_k(+5) on dev_buf
    // 4. barrier
    // 5. spilled_k(+2*i) on dev_buf (IndirectBuffer args)
    // 6. barrier
    // 7. copy dev_buf -> pinned_out AND dev_buf -> unpinned_out
    let mut graph = gpu
        .record(&mut [&mut streams[0]], |seq| {
            seq.submit(0, |e| {
                // SAFETY: all device, pinned, and boxed host buffers outlive the graph and settle below.
                unsafe {
                    e.memset(dev_scratch.addr, 0x00, BYTES)?;
                    e.memory_barrier(MemoryBarrier::transfer_to_transfer())?;
                    e.copy_to_device(dev_buf.addr, pinned_in.addr as *const u8, BYTES)?;
                    e.copy_to_device(dev_scratch.addr, unpinned_in_ptr, 16)?;
                    e.barrier()?;
                    e.launch(&add_k, geom, &add_args)?;
                    e.memory_barrier(MemoryBarrier::compute_to_compute())?;
                    e.launch(&spilled_k, geom, &spilled_args)?;
                    e.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                    e.copy_to_host(pinned_out.addr as *mut u8, dev_buf.addr, BYTES)?;
                    e.copy_to_host(unpinned_out_ptr, dev_buf.addr, BYTES)
                }
            })
        })
        .unwrap();

    assert_eq!(graph.stream_count(), 1);
    assert_eq!(graph.launches(), 2);
    assert_eq!(graph.pooled_instances(), 1);

    settle_stream(&gpu, &pool, &mut streams[0]);

    let expected: Vec<u32> = (0..N as u32).map(|i| (i + 1) + 5 + i * 2).collect();
    // SAFETY: `pinned_out` is settled and exclusively read here.
    let pinned_got = unsafe { std::slice::from_raw_parts(pinned_out.addr as *const u32, N) };
    assert_eq!(
        pinned_got,
        expected.as_slice(),
        "record ran once for real (pinned)"
    );
    assert_eq!(
        &*unpinned_out,
        expected.as_slice(),
        "record ran once for real (unpinned copy_to_host)"
    );

    // Verify initial unpinned copy_to_device landed in `dev_scratch[0..16]`.
    let mut scratch_got = [0u32; 4];
    streams[0]
        .submit(|e| {
            // SAFETY: `scratch_got` outlives the submission settled below.
            unsafe {
                e.copy_to_host(
                    u32_as_bytes_mut(&mut scratch_got).as_mut_ptr(),
                    dev_scratch.addr,
                    16,
                )
            }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);
    assert_eq!(
        scratch_got,
        [100, 200, 300, 400],
        "record ran unpinned copy_to_device with initial host bytes"
    );

    // Mutate `unpinned_in` in place between settled runs and issue 4 back-to-back replays WITHOUT
    // waiting in between; verify pooled instances refresh unpinned htod bytes and reuse cleanly.
    // SAFETY: stream is settled; mutating `unpinned_in` in place preserves provenance for `unpinned_in_ptr`.
    unsafe {
        *unpinned_in.get() = [111, 222, 333, 444];
    }
    // SAFETY: stream is settled; zeroing pinned_out before replays.
    unsafe {
        std::slice::from_raw_parts_mut(pinned_out.addr as *mut u32, N).fill(0);
    }
    unpinned_out.fill(0);

    for _ in 0..4 {
        graph.replay(&mut streams[0]).unwrap();
    }
    let peak_pool = graph.pooled_instances();
    assert!(peak_pool >= 1);
    settle_stream(&gpu, &pool, &mut streams[0]);

    // SAFETY: stream is settled.
    let pinned_got = unsafe { std::slice::from_raw_parts(pinned_out.addr as *const u32, N) };
    assert_eq!(pinned_got, expected.as_slice());
    assert_eq!(&*unpinned_out, expected.as_slice());

    scratch_got = [0u32; 4];
    streams[0]
        .submit(|e| {
            // SAFETY: `scratch_got` outlives the submission settled below.
            unsafe {
                e.copy_to_host(
                    u32_as_bytes_mut(&mut scratch_got).as_mut_ptr(),
                    dev_scratch.addr,
                    16,
                )
            }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);
    assert_eq!(
        scratch_got,
        [111, 222, 333, 444],
        "back-to-back replays observed mutated unpinned copy_to_device host bytes"
    );

    // After retirement, mutate `unpinned_in` again and replay once more: must reuse an idle
    // pooled instance without growing the pool AND observe the refreshed unpinned host bytes.
    // SAFETY: stream is settled; mutating `unpinned_in` in place preserves provenance.
    unsafe {
        *unpinned_in.get() = [555, 666, 777, 888];
    }
    graph.replay(&mut streams[0]).unwrap();
    assert_eq!(
        graph.pooled_instances(),
        peak_pool,
        "retired instance must be reused from the pool"
    );
    scratch_got = [0u32; 4];
    streams[0]
        .submit(|e| {
            // SAFETY: `scratch_got` outlives the submission settled below.
            unsafe {
                e.copy_to_host(
                    u32_as_bytes_mut(&mut scratch_got).as_mut_ptr(),
                    dev_scratch.addr,
                    16,
                )
            }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);
    assert_eq!(
        scratch_got,
        [555, 666, 777, 888],
        "reused pooled instance refreshed unpinned copy_to_device host bytes"
    );

    // Cumulative check: record an in-place +3 graph and run 5 back-to-back replays -> +18 total
    // (1 from record + 5 from replays).
    let accum_buf = dev_mem.alloc(BYTES as u64).unwrap();
    streams[0]
        .submit(|e| {
            // SAFETY: `accum_buf` is live and settled below.
            unsafe { e.memset(accum_buf.addr, 0, BYTES) }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);

    let accum_args = Args::new().device(accum_buf.addr).arg(N as u32).arg(3u32);
    let mut accum_graph = gpu
        .record(&mut [&mut streams[0]], |seq| {
            seq.submit(0, |e| {
                // SAFETY: `accum_buf` is live.
                unsafe { e.launch(&add_k, geom, &accum_args) }
            })
        })
        .unwrap();
    for _ in 0..5 {
        accum_graph.replay(&mut streams[0]).unwrap();
    }
    let mut accum_host = vec![0u32; N];
    streams[0]
        .submit(|e| {
            // SAFETY: `accum_host` outlives the submission settled below.
            unsafe {
                e.copy_to_host(
                    u32_as_bytes_mut(&mut accum_host).as_mut_ptr(),
                    accum_buf.addr,
                    BYTES,
                )
            }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);
    assert_eq!(accum_host, vec![18u32; N]);

    drop(accum_graph);
    drop(graph);
    drop(streams);
    gpu.poll_retirements();
    // SAFETY: all GPU work settled and streams/graphs dropped.
    unsafe {
        dev_mem.free(accum_buf);
        dev_mem.free(dev_buf);
        dev_mem.free(dev_scratch);
        pinned_mem.free(pinned_in);
        pinned_mem.free(pinned_out);
    }
}

// ---------------------------------------------------------------------------
// Test 2: Multi-stream Sequence::order (cross-stream + same-stream), fork-join,
// replay on another stream, replay_on with waits & GraphHold kept values
// ---------------------------------------------------------------------------

#[test]
fn multi_stream_sequence_order_fork_join_and_cross_lane_replay_on() {
    let opts = VulkanGpuOptions::default()
        .with_device_options(VulkanDeviceOptions::default().with_compute_queues(2));
    let Some(gpu) = open_gpu(&opts) else {
        return;
    };
    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();

    const N: usize = 128;
    const BYTES: usize = N * 4;

    let add_mod = VulkanModule::from_image(&gpu, &build_u32_op_spirv("add_k", AluOp::Add)).unwrap();
    let mul_mod = VulkanModule::from_image(&gpu, &build_u32_op_spirv("mul_k", AluOp::Mul)).unwrap();
    let add_k = add_mod.kernel("add_k").unwrap();
    let mul_k = mul_mod.kernel("mul_k").unwrap();

    let (pool, mut streams) = gpu
        .open_lanes(&["a", "b", "c"], StreamOptions::default())
        .unwrap();

    let buf = dev_mem.alloc(BYTES as u64).unwrap();
    let mut host_out = Box::new([0u32; N]);
    let host_out_ptr = u32_as_bytes_mut(&mut *host_out).as_mut_ptr();
    let geom = Launch::linear(N as u32, 64);

    // Sequence across 2 streams:
    // stream 0: memset(buf, 0), order(0, 0) [same-stream barrier], add(+2) -> 2
    // order(0, 1)
    // stream 1: mul(*5) -> 10
    // order(1, 0)
    // stream 0: add(+7) -> 17, barrier, copy_to_host -> host_out
    // Note: if ordering failed, (0+2+7)*5 = 45 or 0*5+2+7 = 9 instead of 17!
    let kept_drops = Arc::new(AtomicUsize::new(0));
    let record_seq = |seq: &mut euhedral_gpu::vulkan::VulkanSequence<'_>| -> Result<(), GpuError> {
        let add2 = Args::new().device(buf.addr).arg(N as u32).arg(2u32);
        let mul5 = Args::new().device(buf.addr).arg(N as u32).arg(5u32);
        let add7 = Args::new().device(buf.addr).arg(N as u32).arg(7u32);
        seq.submit(0, |e| {
            e.keep(Box::new(DropCounter(kept_drops.clone())));
            // SAFETY: `buf` is live.
            unsafe { e.memset(buf.addr, 0, BYTES) }
        })?;
        seq.order(0, 0)?;
        seq.submit(0, |e| {
            // SAFETY: `buf` is live.
            unsafe { e.launch(&add_k, geom, &add2) }
        })?;
        seq.order(0, 1)?;
        seq.submit(1, |e| {
            // SAFETY: `buf` is live.
            unsafe { e.launch(&mul_k, geom, &mul5) }
        })?;
        seq.order(1, 0)?;
        seq.submit(0, |e| {
            // SAFETY: `buf` and `host_out` are live until settled.
            unsafe {
                e.launch(&add_k, geom, &add7)?;
                e.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                e.copy_to_host(host_out_ptr, buf.addr, BYTES)
            }
        })
    };

    let (s0, rest) = streams.split_at_mut(1);
    let (s1, s2) = rest.split_at_mut(1);
    let mut graph = gpu
        .record(&mut [&mut s0[0], &mut s1[0]], record_seq)
        .unwrap();
    assert_eq!(graph.stream_count(), 2);
    assert_eq!(graph.launches(), 3);

    settle_stream(&gpu, &pool, &mut s0[0]);
    assert_eq!(&*host_out, &[17u32; N], "record respected 0->1->0 ordering");

    // Replay the 2-stream graph on stream 2 (a different stream of the same VulkanGpu).
    host_out.fill(0);
    graph.replay(&mut s2[0]).unwrap();
    let slot = Arc::new(RetireSlot::new());
    s2[0].arm_retirement_into(&slot).unwrap();
    wait_until("multi-stream replay RetireSlot arrives", || {
        gpu.poll_retirements();
        slot.arrived()
    });
    assert_eq!(slot.status(), Some(0));
    assert_eq!(
        &*host_out, &[17u32; N],
        "replay on another stream completed all segments and unpinned copy_to_host before RetireSlot"
    );

    // Cross-lane replay_on with external `waits` + `GraphHold`:
    // Lane 2 writes 1 into `buf` (via add +1 after memset 0) and marks `m_init`.
    // Then a second 2-stream graph waits on `m_init` on lane 1, adds +3 on stream 0, orders 0->1,
    // multiplies *4 on stream 1 -> (1 + 3) * 4 = 16!
    let shared_lanes = open_shared_lanes(
        &gpu,
        &[
            ("l0", StreamOptions::default()),
            ("l1", StreamOptions::default()),
            ("l2", StreamOptions::default()),
        ],
    )
    .unwrap();
    let l0 = shared_lanes.pool.lane(LaneId(0)).unwrap().clone();
    let l1 = shared_lanes.pool.lane(LaneId(1)).unwrap().clone();
    let l2 = shared_lanes.pool.lane(LaneId(2)).unwrap().clone();

    let hold_drops = Arc::new(AtomicUsize::new(0));
    let mut hold = GraphHold::new();
    let mut graph_on = gpu
        .record_on(&[&l0, &l1], &mut hold, |seq| {
            let add3 = Args::new().device(buf.addr).arg(N as u32).arg(3u32);
            let mul4 = Args::new().device(buf.addr).arg(N as u32).arg(4u32);
            seq.submit(0, |e| {
                e.keep(Box::new(DropCounter(hold_drops.clone())));
                // SAFETY: `buf` is live.
                unsafe { e.launch(&add_k, geom, &add3) }
            })?;
            seq.order(0, 1)?;
            seq.submit(1, |e| {
                // SAFETY: `buf` is live.
                unsafe {
                    e.launch(&mul_k, geom, &mul4)?;
                    e.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                    e.copy_to_host(host_out_ptr, buf.addr, BYTES)
                }
            })
        })
        .unwrap();
    settle_lane(&gpu, &l0);
    assert!(!hold.is_empty());

    // Prepare `buf` = 1 on lane 2, then replay `graph_on` on lane 1 behind `m_init`.
    host_out.fill(0);
    let ((), m_init) = l2
        .submit_marked(|e| {
            // SAFETY: `buf` is live.
            unsafe {
                e.memset(buf.addr, 0, BYTES)?;
                e.barrier()?;
                e.launch(
                    &add_k,
                    geom,
                    &Args::new().device(buf.addr).arg(N as u32).arg(1u32),
                )
            }
        })
        .unwrap();

    let mut replay_hold = GraphHold::new();
    graph_on
        .replay_on(&l1, &[m_init], &mut replay_hold)
        .unwrap();
    let m_done = l1.mark().unwrap();
    wait_until("replay_on marker completes", || {
        gpu.poll_retirements();
        shared_lanes.queues.reached(m_done)
    });
    assert_eq!(
        &*host_out, &[16u32; N],
        "replay_on waited on cross-lane marker and joined aux stream before completing"
    );

    // Verify GraphHold keeps values alive even after graph drops, then releases them on release().
    drop(graph_on);
    assert_eq!(
        hold_drops.load(Ordering::Acquire),
        0,
        "holds keep frozen values alive after graph drops"
    );
    hold.release();
    assert_eq!(hold_drops.load(Ordering::Acquire), 0);
    replay_hold.release();
    assert_eq!(
        hold_drops.load(Ordering::Acquire),
        1,
        "releasing last hold drops kept value"
    );

    drop(graph);
    drop(streams);
    drop((l0, l1, l2, shared_lanes));
    gpu.poll_retirements();
    // SAFETY: all work settled.
    unsafe { dev_mem.free(buf) };
}

// ---------------------------------------------------------------------------
// Test 3: update, unchanged, and rerecord (same & changed shapes)
// ---------------------------------------------------------------------------

#[test]
fn update_unchanged_and_rerecord_handle_same_and_changed_shapes() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();

    const N: usize = 64;
    const BYTES: usize = N * 4;

    let add_mod = VulkanModule::from_image(&gpu, &build_u32_op_spirv("add_k", AluOp::Add)).unwrap();
    let mul_mod = VulkanModule::from_image(&gpu, &build_u32_op_spirv("mul_k", AluOp::Mul)).unwrap();
    let add_k = add_mod.kernel("add_k").unwrap();
    let mul_k = mul_mod.kernel("mul_k").unwrap();

    let (pool, mut streams) = gpu.open_lanes(&["main"], StreamOptions::default()).unwrap();
    let buf_a = dev_mem.alloc(BYTES as u64).unwrap();
    let buf_b = dev_mem.alloc(BYTES as u64).unwrap();
    let geom = Launch::linear(N as u32, 64);

    let seq_add = |seq: &mut euhedral_gpu::vulkan::VulkanSequence<'_>,
                   dst: u64,
                   val: u32|
     -> Result<(), GpuError> {
        let args = Args::new().device(dst).arg(N as u32).arg(val);
        seq.submit(0, |e| {
            // SAFETY: `dst` is a live device buffer.
            unsafe {
                e.memset(dst, 0, BYTES)?;
                e.barrier()?;
                e.launch(&add_k, geom, &args)
            }
        })
    };

    // Fingerprint matches recorded graph regardless of arg values.
    let fp_a = gpu.fingerprint(1, |q| seq_add(q, buf_a.addr, 999)).unwrap();
    let mut graph = gpu
        .record(&mut [&mut streams[0]], |q| seq_add(q, buf_a.addr, 10))
        .unwrap();
    assert_eq!(graph.fingerprint(), fp_a);
    settle_stream(&gpu, &pool, &mut streams[0]);

    // unchanged(): identical args -> Some(true), changed args -> Some(false), changed shape -> ShapeChanged.
    assert_eq!(
        gpu.unchanged(&mut graph, |q| seq_add(q, buf_a.addr, 10))
            .unwrap(),
        Some(true)
    );
    assert_eq!(
        gpu.unchanged(&mut graph, |q| seq_add(q, buf_a.addr, 42))
            .unwrap(),
        Some(false)
    );
    assert!(matches!(
        gpu.unchanged(&mut graph, |q| seq_add(q, buf_b.addr, 10)),
        Err(GpuError::ShapeChanged { .. })
    ));

    // update() with changed shape returns ShapeChanged and leaves recorded args intact.
    assert!(matches!(
        gpu.update(&mut graph, |q| {
            q.submit(0, |e| {
                // SAFETY: probe-only validation.
                unsafe {
                    e.launch(
                        &mul_k,
                        geom,
                        &Args::new().device(buf_a.addr).arg(N as u32).arg(3u32),
                    )
                }
            })
        }),
        Err(GpuError::ShapeChanged { .. })
    ));
    assert_eq!(
        gpu.unchanged(&mut graph, |q| seq_add(q, buf_a.addr, 10))
            .unwrap(),
        Some(true),
        "failed shape-changed update must not mutate graph"
    );

    // Back-to-back update + replay: first replay writes 100 into buf_a, immediately update to
    // write 200 into buf_b (same memset target buf_a, different launch target arg!) so an
    // in-flight replay keeps its own recorded command buffer and arguments.
    let seq_two_targets = |seq: &mut euhedral_gpu::vulkan::VulkanSequence<'_>,
                           target: u64,
                           val: u32|
     -> Result<(), GpuError> {
        let args = Args::new().device(target).arg(N as u32).arg(val);
        seq.submit(0, |e| {
            // SAFETY: `target` is live.
            unsafe { e.launch(&add_k, geom, &args) }
        })
    };
    streams[0]
        .submit(|e| {
            // SAFETY: `buf_a` and `buf_b` are live.
            unsafe {
                e.memset(buf_a.addr, 0, BYTES)?;
                e.memset(buf_b.addr, 0, BYTES)
            }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);

    let mut arg_graph = gpu
        .record(&mut [&mut streams[0]], |q| {
            seq_two_targets(q, buf_a.addr, 100)
        })
        .unwrap();
    // Immediately update while first run may still be in flight and replay targeting buf_b.
    gpu.update(&mut arg_graph, |q| seq_two_targets(q, buf_b.addr, 200))
        .unwrap();
    arg_graph.replay(&mut streams[0]).unwrap();

    let mut out_a = vec![0u32; N];
    let mut out_b = vec![0u32; N];
    streams[0]
        .submit(|e| {
            // SAFETY: `out_a` and `out_b` outlive the submission settled below.
            unsafe {
                e.copy_to_host(u32_as_bytes_mut(&mut out_a).as_mut_ptr(), buf_a.addr, BYTES)?;
                e.copy_to_host(u32_as_bytes_mut(&mut out_b).as_mut_ptr(), buf_b.addr, BYTES)
            }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);
    assert_eq!(out_a, vec![100u32; N]);
    assert_eq!(out_b, vec![200u32; N]);

    // rerecord() with same shape -> Rerecorded::Updated; then rerecord() with changed shape ->
    // Rerecorded::Instantiated (while an earlier replay is still in flight!).
    graph.replay(&mut streams[0]).unwrap();
    let how_same = gpu
        .rerecord(&mut graph, &mut [&mut streams[0]], |q| {
            seq_add(q, buf_a.addr, 55)
        })
        .unwrap();
    assert_eq!(how_same, Rerecorded::Updated);
    assert_eq!(graph.launches(), 1);

    let how_changed = gpu
        .rerecord(&mut graph, &mut [&mut streams[0]], |q| {
            let add_args = Args::new().device(buf_a.addr).arg(N as u32).arg(7u32);
            let mul_args = Args::new().device(buf_a.addr).arg(N as u32).arg(3u32);
            q.submit(0, |e| {
                // SAFETY: `buf_a` is live.
                unsafe {
                    e.memset(buf_a.addr, 0, BYTES)?;
                    e.barrier()?;
                    e.launch(&add_k, geom, &add_args)?;
                    e.barrier()?;
                    e.launch(&mul_k, geom, &mul_args)
                }
            })
        })
        .unwrap();
    assert_eq!(how_changed, Rerecorded::Instantiated);
    assert_eq!(graph.launches(), 2);

    out_a.fill(0);
    streams[0]
        .submit(|e| {
            // SAFETY: `out_a` outlives the submission settled below.
            unsafe { e.copy_to_host(u32_as_bytes_mut(&mut out_a).as_mut_ptr(), buf_a.addr, BYTES) }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);
    assert_eq!(out_a, vec![21u32; N]);

    // Replay the re-instantiated graph and confirm exact output.
    graph.replay(&mut streams[0]).unwrap();
    out_a.fill(0);
    streams[0]
        .submit(|e| {
            // SAFETY: `out_a` outlives the submission settled below.
            unsafe { e.copy_to_host(u32_as_bytes_mut(&mut out_a).as_mut_ptr(), buf_a.addr, BYTES) }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);
    assert_eq!(out_a, vec![21u32; N]);

    drop((arg_graph, graph, streams));
    gpu.poll_retirements();
    // SAFETY: all GPU work settled.
    unsafe {
        dev_mem.free(buf_a);
        dev_mem.free(buf_b);
    }
}

// ---------------------------------------------------------------------------
// Test 4: GraphCache (LRU + LFU) and SharedGraphCache (LRU + LFU + replay_as_recorded)
// ---------------------------------------------------------------------------

struct AddBody {
    kernel: VulkanKernel,
    buf: u64,
    count: u32,
    delta: u32,
    drops: Option<Arc<AtomicUsize>>,
}

impl GraphBody<VulkanGpu> for AddBody {
    fn enqueue<E: Enqueue<Kernel = VulkanKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
        let args = Args::new().device(self.buf).arg(self.count).arg(self.delta);
        if let Some(drops) = &self.drops {
            enq.keep_with(|| DropCounter(drops.clone()));
        }
        // SAFETY: `self.buf` is a live device buffer of `self.count` u32s.
        unsafe { enq.launch(&self.kernel, Launch::linear(self.count, 64), &args) }
    }
}

#[test]
fn graph_cache_lru_and_lfu_with_vulkan_gpu() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();

    const N: usize = 64;
    const BYTES: usize = N * 4;

    let add_mod = VulkanModule::from_image(&gpu, &build_u32_op_spirv("add_k", AluOp::Add)).unwrap();
    let add_k = add_mod.kernel("add_k").unwrap();

    // Part A: Owned GraphCache with LRU vs LFU eviction on VulkanGpu.
    let (pool, mut streams) = gpu
        .open_lanes(&["cache"], StreamOptions::default())
        .unwrap();
    let buf_lru = dev_mem.alloc(BYTES as u64).unwrap();
    let buf_lfu = dev_mem.alloc(BYTES as u64).unwrap();
    streams[0]
        .submit(|e| {
            // SAFETY: buffers are live.
            unsafe {
                e.memset(buf_lru.addr, 0, BYTES)?;
                e.memset(buf_lfu.addr, 0, BYTES)
            }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);

    let mut lru = GraphCache::<VulkanGpu, u64>::with_capacity(2);
    let mut lfu = GraphCache::<VulkanGpu, u64, _>::with_capacity_and_eviction(
        2,
        LfuEviction::with_capacity(2),
    )
    .unwrap();
    let mut body_lru = AddBody {
        kernel: add_k.clone(),
        buf: buf_lru.addr,
        count: N as u32,
        delta: 1,
        drops: None,
    };
    let mut body_lfu = AddBody {
        kernel: add_k.clone(),
        buf: buf_lfu.addr,
        count: N as u32,
        delta: 1,
        drops: None,
    };

    // Hot key 1 (1 record + 3 replays with changing args = 4 runs), then cold keys 10, 11, 12.
    assert_eq!(
        lru.run(&gpu, &mut streams[0], 1, &mut body_lru).unwrap(),
        Ran::Recorded
    );
    assert_eq!(
        lfu.run(&gpu, &mut streams[0], 1, &mut body_lfu).unwrap(),
        Ran::Recorded
    );
    for d in [2u32, 3, 4] {
        body_lru.delta = d;
        body_lfu.delta = d;
        assert_eq!(
            lru.run(&gpu, &mut streams[0], 1, &mut body_lru).unwrap(),
            Ran::Replayed
        );
        assert_eq!(
            lfu.run(&gpu, &mut streams[0], 1, &mut body_lfu).unwrap(),
            Ran::Replayed
        );
    }
    body_lru.delta = 5;
    body_lfu.delta = 5;
    for cold in [10u64, 11, 12] {
        assert_eq!(
            lru.run(&gpu, &mut streams[0], cold, &mut body_lru).unwrap(),
            Ran::Recorded
        );
        assert_eq!(
            lfu.run(&gpu, &mut streams[0], cold, &mut body_lfu).unwrap(),
            Ran::Recorded
        );
    }
    // LRU evicted key 1; LFU kept hot key 1 resident.
    assert!(!lru.contains(&1));
    assert!(lfu.contains(&1));
    assert_eq!(
        lru.run(&gpu, &mut streams[0], 1, &mut body_lru).unwrap(),
        Ran::Recorded
    );
    assert_eq!(
        lfu.run(&gpu, &mut streams[0], 1, &mut body_lfu).unwrap(),
        Ran::Replayed
    );

    let mut out_lru = vec![0u32; N];
    let mut out_lfu = vec![0u32; N];
    streams[0]
        .submit(|e| {
            // SAFETY: `out_lru` and `out_lfu` outlive the settled submission.
            unsafe {
                e.copy_to_host(
                    u32_as_bytes_mut(&mut out_lru).as_mut_ptr(),
                    buf_lru.addr,
                    BYTES,
                )?;
                e.copy_to_host(
                    u32_as_bytes_mut(&mut out_lfu).as_mut_ptr(),
                    buf_lfu.addr,
                    BYTES,
                )
            }
        })
        .unwrap();
    settle_stream(&gpu, &pool, &mut streams[0]);
    let expected_sum = 1 + 2 + 3 + 4 + 5 + 5 + 5 + 5;
    assert_eq!(out_lru, vec![expected_sum; N]);
    assert_eq!(out_lfu, vec![expected_sum; N]);
    assert!(lru.free_stale() >= 2);
    assert!(lfu.free_stale() >= 2);

    // Part B: SharedGraphCache with LFU, GraphHold kept-value retirement, and replay_as_recorded
    // (exercising `VulkanGpu::unchanged`).
    let shared_lanes = open_shared_lanes(&gpu, &[("shared", StreamOptions::default())]).unwrap();
    let lane = shared_lanes.pool.lane(LaneId(0)).unwrap().clone();
    let buf_shared = dev_mem.alloc(BYTES as u64).unwrap();
    lane.submit(|e| {
        // SAFETY: `buf_shared` is live.
        unsafe { e.memset(buf_shared.addr, 0, BYTES) }
    })
    .unwrap();
    settle_lane(&gpu, &lane);

    let shared_lfu = SharedGraphCache::<VulkanGpu, u64, _>::with_capacity_and_eviction(
        2,
        LfuEviction::with_capacity(2),
    )
    .unwrap();
    shared_lfu.set_replay_as_recorded(true);

    let drops = Arc::new(AtomicUsize::new(0));
    let mut hold = GraphHold::new();
    let mut body = AddBody {
        kernel: add_k,
        buf: buf_shared.addr,
        count: N as u32,
        delta: 7,
        drops: Some(drops.clone()),
    };

    // 1st sighting runs directly, 2nd records, 3rd+4th replay via unchanged fast path.
    assert_eq!(
        shared_lfu
            .run(&gpu, &lane, 1, &mut body, &mut hold)
            .unwrap(),
        Ran::Direct
    );
    assert_eq!(
        shared_lfu
            .run(&gpu, &lane, 1, &mut body, &mut hold)
            .unwrap(),
        Ran::Recorded
    );
    assert_eq!(
        shared_lfu
            .run(&gpu, &lane, 1, &mut body, &mut hold)
            .unwrap(),
        Ran::Replayed
    );
    assert_eq!(
        shared_lfu
            .run(&gpu, &lane, 1, &mut body, &mut hold)
            .unwrap(),
        Ran::Replayed
    );

    // Warm cold keys 20 and 21 -> LFU keeps hot key 1 resident and evicts cold key 20.
    assert_eq!(
        shared_lfu
            .warm(&gpu, &lane, 20, &mut body, &mut hold)
            .unwrap(),
        Ran::Recorded
    );
    assert_eq!(
        shared_lfu
            .warm(&gpu, &lane, 21, &mut body, &mut hold)
            .unwrap(),
        Ran::Recorded
    );
    assert!(shared_lfu.contains(&1));
    assert!(!shared_lfu.contains(&20));

    let mut out_shared = vec![0u32; N];
    lane.submit(|e| {
        // SAFETY: `out_shared` outlives the submission settled below.
        unsafe {
            e.copy_to_host(
                u32_as_bytes_mut(&mut out_shared).as_mut_ptr(),
                buf_shared.addr,
                BYTES,
            )
        }
    })
    .unwrap();
    settle_lane(&gpu, &lane);
    // 6 total runs * 7 = 42.
    assert_eq!(out_shared, vec![42u32; N]);

    // Drop cache while hold still retains kept values, then release hold.
    drop(shared_lfu);
    assert!(!hold.is_empty());
    let drops_before_release = drops.load(Ordering::Acquire);
    hold.release();
    assert!(
        drops.load(Ordering::Acquire) > drops_before_release,
        "releasing GraphHold drops retained values"
    );

    drop((lru, lfu, streams, lane, shared_lanes));
    gpu.poll_retirements();
    // SAFETY: all GPU work settled.
    unsafe {
        dev_mem.free(buf_lru);
        dev_mem.free(buf_lfu);
        dev_mem.free(buf_shared);
    }
}

// ---------------------------------------------------------------------------
// Test 5: Dropping VulkanGraph while replay is in flight defers teardown safely
// ---------------------------------------------------------------------------

#[test]
fn graph_drop_while_replay_in_flight_defers_teardown_safely() {
    let Some(gpu) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let mem_opts = VulkanMemoryOptions::default()
        .with_slab_bytes(1 << 20)
        .with_alignment(256);
    let dev_mem = VulkanDeviceMemory::new(gpu.device().clone(), LocationId(0), mem_opts).unwrap();

    const N: usize = 64;
    const BYTES: usize = N * 4;

    let spilled_mod =
        VulkanModule::from_image(&gpu, &build_spilled_add_spirv("spilled_add", N as u32)).unwrap();
    let spilled_k = spilled_mod
        .kernel_vulkan(
            "spilled_add",
            &VulkanKernelOptions::default().with_args_mode(VulkanArgsMode::IndirectBuffer),
        )
        .unwrap();

    let (_pool, mut streams) = gpu
        .open_lanes(&["drop_lane"], StreamOptions::default())
        .unwrap();
    let buf = dev_mem.alloc(BYTES as u64).unwrap();
    let mut host_out = Box::new([0u32; N]);
    let host_out_ptr = u32_as_bytes_mut(&mut *host_out).as_mut_ptr();

    let mut args = Args::new().device(buf.addr).arg(N as u32);
    for i in 0..N as u32 {
        args = args.arg(i + 10);
    }

    let kept_drops = Arc::new(AtomicUsize::new(0));
    let mut graph = gpu
        .record(&mut [&mut streams[0]], |seq| {
            seq.submit(0, |e| {
                e.keep(Box::new(DropCounter(kept_drops.clone())));
                // SAFETY: `buf` and `host_out` stay live until RetireSlot arrives below.
                unsafe {
                    e.memset(buf.addr, 0, BYTES)?;
                    e.barrier()?;
                    e.launch(&spilled_k, Launch::linear(N as u32, 64), &args)?;
                    e.memory_barrier(MemoryBarrier::compute_to_transfer())?;
                    e.copy_to_host(host_out_ptr, buf.addr, BYTES)
                }
            })
        })
        .unwrap();

    // Replay multiple times back-to-back, arm a RetireSlot, and drop both `VulkanGraph` AND
    // `VulkanKernel`/`VulkanModule` immediately while replays are still in flight!
    host_out.fill(0);
    graph.replay(&mut streams[0]).unwrap();
    graph.replay(&mut streams[0]).unwrap();
    let slot = Arc::new(RetireSlot::new());
    streams[0].arm_retirement_into(&slot).unwrap();
    drop(graph);
    drop(spilled_k);
    drop(spilled_mod);

    wait_until("deferred graph replay retires cleanly", || {
        gpu.poll_retirements();
        slot.arrived()
    });
    assert_eq!(slot.status(), Some(0));
    assert_eq!(gpu.poisoned(), None);
    let expected: Vec<u32> = (0..N as u32).map(|i| i + 10).collect();
    assert_eq!(&*host_out, expected.as_slice());

    drop(streams);
    gpu.poll_retirements();
    assert_eq!(kept_drops.load(Ordering::Acquire), 1);
    // SAFETY: all GPU work settled.
    unsafe { dev_mem.free(buf) };
}

// ---------------------------------------------------------------------------
// Test 6: Refusals (foreign device, empty/duplicate streams, invalid waits
// leaving hold untouched, out-of-range indices, and raw_stream() behavior)
// ---------------------------------------------------------------------------

#[test]
fn graph_refusals_foreign_device_empty_streams_invalid_waits_and_raw_stream() {
    let Some(gpu_a) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };
    let Some(gpu_b) = open_gpu(&VulkanGpuOptions::default()) else {
        return;
    };

    let (_pool_a, mut streams_a) = gpu_a
        .open_lanes(&["a0", "a1"], StreamOptions::default())
        .unwrap();
    let (_pool_b, mut streams_b) = gpu_b.open_lanes(&["b0"], StreamOptions::default()).unwrap();

    let shared_a = open_shared_lanes(
        &gpu_a,
        &[
            ("sa0", StreamOptions::default()),
            ("sa1", StreamOptions::default()),
        ],
    )
    .unwrap();
    let shared_b = open_shared_lanes(&gpu_b, &[("sb0", StreamOptions::default())]).unwrap();
    let lane_a0 = shared_a.pool.lane(LaneId(0)).unwrap().clone();
    let lane_b0 = shared_b.pool.lane(LaneId(0)).unwrap().clone();

    // 1. Empty streams/lanes and zero-stream fingerprint are refused cleanly.
    assert!(matches!(
        gpu_a.fingerprint(0, |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));
    let mut empty_streams: [&mut VulkanStream; 0] = [];
    assert!(matches!(
        gpu_a.record(&mut empty_streams, |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));
    let mut hold = GraphHold::new();
    assert!(matches!(
        gpu_a.record_on(&[], &mut hold, |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));
    // Duplicate lanes in record_on are refused cleanly.
    assert!(matches!(
        gpu_a.record_on(&[&lane_a0, &lane_a0], &mut hold, |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));

    // 2. Out-of-range stream indices in submit() and order() are refused.
    gpu_a
        .fingerprint(2, |seq| {
            assert!(matches!(
                seq.submit(2, |_| Ok(())),
                Err(GpuError::Invalid(_))
            ));
            assert!(matches!(seq.order(0, 2), Err(GpuError::Invalid(_))));
            assert!(matches!(seq.order(2, 0), Err(GpuError::Invalid(_))));
            assert!(seq.order(1, 1).is_ok());
            Ok(())
        })
        .unwrap();

    // 3. raw_stream() inside Sequence returns None and sets library_stream_requested() in probe
    //    mode, and causes record() / record_on() to return Err(GpuError::Invalid).
    let asked = Cell::new(false);
    gpu_a
        .fingerprint(1, |seq| {
            seq.submit(0, |e| {
                assert!(e.raw_stream().is_none());
                Ok(())
            })?;
            asked.set(seq.library_stream_requested());
            Ok(())
        })
        .unwrap();
    assert!(
        asked.get(),
        "fingerprint pass must report library_stream_requested"
    );

    assert!(matches!(
        gpu_a.record(&mut [&mut streams_a[0]], |seq| {
            seq.submit(0, |e| {
                assert!(e.raw_stream().is_none());
                Ok(())
            })
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        gpu_a.record_on(&[&lane_a0], &mut hold, |seq| {
            seq.submit(0, |e| {
                assert!(e.raw_stream().is_none());
                Ok(())
            })
        }),
        Err(GpuError::Invalid(_))
    ));
    assert!(
        hold.is_empty(),
        "refused record_on must leave hold untouched"
    );

    // 4. Foreign device refusals on record, replay, replay_on, update, unchanged, rerecord.
    assert!(matches!(
        gpu_a.record(&mut [&mut streams_b[0]], |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        gpu_a.record_on(&[&lane_b0], &mut hold, |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));

    let kept_drops = Arc::new(AtomicUsize::new(0));
    let mut graph_a = gpu_a
        .record(&mut [&mut streams_a[0]], |seq| {
            seq.submit(0, |e| {
                e.keep(Box::new(DropCounter(kept_drops.clone())));
                e.barrier()
            })
        })
        .unwrap();
    assert!(matches!(
        graph_a.replay(&mut streams_b[0]),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        graph_a.replay_on(&lane_b0, &[], &mut hold),
        Err(GpuError::Invalid(_))
    ));
    assert!(
        hold.is_empty(),
        "refused foreign replay_on must leave hold untouched"
    );
    assert!(matches!(
        gpu_b.update(&mut graph_a, |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        gpu_b.unchanged(&mut graph_a, |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));
    assert!(matches!(
        gpu_b.rerecord(&mut graph_a, &mut [&mut streams_b[0]], |_| Ok(())),
        Err(GpuError::Invalid(_))
    ));

    // 5. Invalid waits on replay_on (foreign-pool marker and unissued future marker) return
    //    Err(GpuError::Invalid) and leave `hold` completely untouched.
    let foreign_marker = Marker::new(QueueId::next(), LaneId(0), 1);
    assert!(matches!(
        graph_a.replay_on(&lane_a0, &[foreign_marker], &mut hold),
        Err(GpuError::Invalid(_))
    ));
    assert!(
        hold.is_empty(),
        "invalid foreign marker must leave hold untouched"
    );

    let unissued_marker = Marker::new(lane_a0.id(), LaneId(0), lane_a0.issued() + 99);
    assert!(matches!(
        graph_a.replay_on(&lane_a0, &[unissued_marker], &mut hold),
        Err(GpuError::Invalid(_))
    ));
    assert!(hold.is_empty(), "unissued marker must leave hold untouched");

    // Clean shutdown.
    let m = streams_a[0].mark().unwrap();
    wait_until("graph_a initial run settles", || {
        gpu_a.poll_retirements();
        streams_a[0].shared().completed() >= m.value
    });
    drop((
        graph_a, streams_a, streams_b, lane_a0, lane_b0, shared_a, shared_b,
    ));
    gpu_a.poll_retirements();
    gpu_b.poll_retirements();
    assert_eq!(kept_drops.load(Ordering::Acquire), 1);
}
