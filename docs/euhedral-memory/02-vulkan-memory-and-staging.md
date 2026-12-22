# Vulkan memory and staging

This page describes the architecture and lifecycles of `euhedral-memory`'s `vulkan` module (feature `vulkan`): device creation vs. raw-handle adoption, queue selection, device-local and pinned-host slab allocators, lock-free `BufferTable` translation, `StagingRing` chunk recycling, and cross-API external memory import. Each diagram states what its arrows represent.

## `VulkanDevice` lifecycle: open vs. raw adoption

`VulkanDevice` loads the platform Vulkan loader dynamically through `ash::Entry::load`, so building needs no Vulkan SDK link dependency. A missing loader fails cleanly with `VulkanError::Load`.

Process-wide cold lifecycle state in `device.rs` prevents dynamic loader unload races and overlapping driver teardown:

- **`SHARED_ENTRY` (`OnceLock<ash::Entry>`):** Caches the dynamically loaded Vulkan loader once loaded so `dlclose` never races live users. Failed loads are not cached, allowing later retries.
- **`SHARED_INSTANCE` (`OnceLock<(ash::Entry, ash::Instance, u32)>`):** Caches the default process-wide `VkInstance` (and its negotiated API version `1.2` or `1.3`) reused by `VulkanDevice::device_count()` and default `VulkanDevice::open()` calls where `options.extra_instance_extensions` is empty. `options.application_name` applies only on first initialization of `SHARED_INSTANCE` and is ignored once initialized (including when `device_count()` ran first).
- **Dedicated `VkInstance` (`owns_instance = true`):** When `options.extra_instance_extensions` is non-empty, `VulkanDevice::open()` creates a dedicated `VkInstance` using `options.application_name` behind an error-safe `InstanceGuard` (which destroys the temporary instance on early error returns). Once device creation succeeds, the owned `VulkanDevice` destroys that dedicated `VkInstance` on drop.
- **`VULKAN_LIFECYCLE` (`LifecycleMutex<LifecycleToken>`):** Cold-path lock serializing `VulkanDevice::device_count`, `VulkanDevice::open`, and owned `VulkanDevice::drop` (with `LifecycleToken` witnessing lock ownership for `shared_entry`, `shared_default_instance`, `load_and_create_instance`, and `InstanceGuard::drop`). `VulkanDevice::from_raw`, adopted `Drop`, and all handle, queue, property, and buffer-table accessors remain lock-free.

Two construction paths produce an `Arc<VulkanDevice>`:

1. **`VulkanDevice::open(ordinal, options)` (`owned = true`):** Validates `VulkanDeviceOptions` (`compute_queues >= 1`, `buffer_table_capacity >= 1`), acquires `VULKAN_LIFECYCLE`, obtains either `SHARED_INSTANCE` (`owns_instance = false`) or a dedicated `VkInstance` behind `InstanceGuard` (`owns_instance = true`), selects physical device `ordinal`, verifies required baseline features (`bufferDeviceAddress`, `timelineSemaphore`, `scalarBlockLayout`, and `synchronization2` from Vulkan 1.3 core or `VK_KHR_synchronization2`), auto-enables platform external memory (`VK_KHR_external_memory_fd` on Unix, `VK_KHR_external_memory_win32` on Windows) and `maintenance4` when available, runs `select_queue_families`, allocates two fixed-capacity `BufferTable`s (`device_buffers` and `host_buffers`), creates the logical `VkDevice`, and fetches the compute and optional transfer `vk::Queue` handles.
2. **`unsafe fn VulkanDevice::from_raw(raw: VulkanRawDevice)` (`owned = false`, `owns_instance = false`):** Lock-free adoption of caller-owned `ash::Entry`, `ash::Instance`, `vk::PhysicalDevice`, `ash::Device`, and queue handles after validating non-null handles, API version `>= 1.2`, non-empty `compute_queues`, queue-family flags/counts, and `buffer_table_capacity`. Queries physical device properties and creates fresh `device_buffers` and `host_buffers` tables.

Arrows in this state diagram show lifecycle transitions from construction to `Drop`.

```mermaid
stateDiagram-v2
    [*] --> OwnedSharedInst: "VulkanDevice::open (empty extra_instance_extensions; reuses SHARED_INSTANCE)"
    [*] --> OwnedDedicatedInst: "VulkanDevice::open (non-empty extra_instance_extensions; owns_instance == true)"
    [*] --> AdoptedDevice: "VulkanDevice::from_raw (lock-free; owned == false)"

    OwnedSharedInst --> DestroyDeviceOnly: "last Arc dropped (locks VULKAN_LIFECYCLE)"
    DestroyDeviceOnly --> [*]: "vkDestroyDevice only; SHARED_ENTRY and SHARED_INSTANCE stay resident"

    OwnedDedicatedInst --> DestroyDeviceAndInst: "last Arc dropped (locks VULKAN_LIFECYCLE)"
    DestroyDeviceAndInst --> [*]: "vkDestroyDevice then vkDestroyInstance; SHARED_ENTRY stays resident"

    AdoptedDevice --> LeaveHandlesUntouched: "last Arc dropped (lock-free; owned == false)"
    LeaveHandlesUntouched --> [*]: "caller retains VkDevice and VkInstance ownership"
```

**Ownership and sharing invariants:** Callers should open one `Arc<VulkanDevice>` per physical GPU and share it across threads, retiring all submitted device work before dropping the last handle. `VulkanDevice::drop` issues zero blocking device-idle waits. Owned devices (`is_owned() == true`) lock `VULKAN_LIFECYCLE` and destroy their `VkDevice` (plus their dedicated `VkInstance` when `owns_instance == true`), while `SHARED_ENTRY` and `SHARED_INSTANCE` stay resident for the process. Adopted devices (`is_owned() == false`) drop lock-free and never destroy caller-owned handles.

### Queue selection and raw handle accessors

`select_queue_families(families, options)` picks queues deterministically from `VulkanQueueFamily` descriptors:

- **Compute family:** Requires `COMPUTE` with `queue_count > 0`. Ranks candidates by `(dedicated: !GRAPHICS, enough: queue_count >= compute_queues, largest queue_count, lowest family_index)` and clamps `compute_count` to `compute.queue_count`.
- **Transfer family (when `transfer_queues > 0`):** First searches families other than `compute_family` that support `TRANSFER`, `COMPUTE`, or `GRAPHICS`, ranking by `(dedicated: TRANSFER && !GRAPHICS && !COMPUTE, enough, largest queue_count, lowest family_index)`. If no second family exists, falls back to spare distinct queues on `compute_family` immediately following the compute queues (`compute_count..compute_count + transfer_count`). If no spare queues remain, `transfer_family` is `None`.

Raw handle and metadata accessors on `VulkanDevice` (`Send + Sync`, immutable after construction):

- `raw_entry()`, `raw_instance()`, `raw_physical_device()`, `raw_device()`, `is_owned()`
- `compute_queue_family()`, `compute_queue_count()`, `compute_queue(index)`
- `transfer_queue_family()`, `transfer_queue_count()`, `transfer_queue(index)`, `raw_queue(family, index)`
- `queue_families()`, `properties()`, `find_memory_type(type_bits, required, preferred)`
- `device_buffers()`, `host_buffers()`

Individual `vk::Queue` submissions still require external synchronization per the Vulkan specification.

## Slab allocators (`VulkanDeviceMemory` and `VulkanPinnedHost`)

`VulkanDeviceMemory` and `VulkanPinnedHost` both implement `Backend` (`free_blocks() == false`) over one shared internal slab allocator (`VulkanSlabPool`) parameterized by domain (`Device` vs. `Host`) and `VulkanMemoryOptions` (`slab_bytes`, `alignment`, `max_cached_bytes`).

| Backend | Memory properties | `VkBuffer` usage | `Block::addr` meaning | Registered table |
|---|---|---|---|---|
| `VulkanDeviceMemory` | Required: `DEVICE_LOCAL` | `SHADER_DEVICE_ADDRESS \| TRANSFER_SRC \| TRANSFER_DST \| STORAGE_BUFFER` (`MemoryAllocateFlags::DEVICE_ADDRESS`) | 64-bit GPU virtual address (`vkGetBufferDeviceAddress`) | `device.device_buffers()` |
| `VulkanPinnedHost` | Required: `HOST_VISIBLE \| HOST_COHERENT`; preferred: `HOST_CACHED` | `TRANSFER_SRC \| TRANSFER_DST` (persistently mapped via `vkMapMemory`) | Exposed 64-bit host virtual address (`ptr.expose_provenance() as u64`) | `device.host_buffers()` |

Arrows in this flowchart show allocation and free paths across the lock-free fast path and cold slab management. Dashed arrows mark cold-path operations serialized by `LifecycleMutex`.

```mermaid
flowchart TB
    Alloc["Backend::alloc(bytes)"] --> FitCheck{"class <= slab_bytes?"}
    FitCheck -->|"yes (pooled size class)"| FastPop["SizeClassPool::pop(class_idx)"]
    FastPop -->|"hit (lock-free)"| ReturnBlock["Return Block(addr, class, POOLED_HANDLE)"]
    FastPop -.->|"miss (cold LifecycleMutex)"| ColdAlloc["Drain overflow MpscQueue -> pop cold_free -> bump-carve slab -> or vkCreateBuffer + vkAllocateMemory + BufferTable::insert"]
    ColdAlloc -.-> ReturnBlock
    FitCheck -.->|"no (oversized)"| Dedicated["Create dedicated slab + BufferTable::insert -> Block(addr, aligned_size, DEDICATED_HANDLE)"]

    Free["Backend::free(block)"] --> HandleCheck{"DEDICATED_HANDLE?"}
    HandleCheck -.->|"yes (cold LifecycleMutex)"| DestroyDed["BufferTable::remove -> unmap (Host) -> vkDestroyBuffer + vkFreeMemory"]
    HandleCheck -->|"no (pooled)"| CapCheck{"cached + class <= max_cached_bytes?"}
    CapCheck -->|"yes"| FastPush["SizeClassPool::push(class_idx, addr) (lock-free)"]
    CapCheck -->|"no or pool full"| Overflow["overflow MpscQueue::offer(class_idx, addr, class) (lock-free)"]
```

- **Steady-state reuse:** Cache entry storage is allocated at construction. Pooled `alloc` hits and pooled `free` calls are lock-free through `SizeClassPool` and the unbounded overflow `MpscQueue`.
- **Cold reclamation:** `trim()` locks `LifecycleMutex`, drains `SizeClassPool`, `cold_free`, and the overflow queue, destroys any pooled slab whose returned bytes equal its carved bytes (unregistering it from `BufferTable` before freeing Vulkan handles), and re-inserts surviving blocks. `Drop` unregisters and destroys all pooled and dedicated slabs directly.
- **Host I/O compatibility:** Because `VulkanPinnedHost` returns persistently mapped host virtual addresses in `Block::addr`, callers can wrap its allocations directly in `HostAllocation` and `IoMemory`.

## Lock-free address translation (`BufferTable` and `BufferRegion`)

Vulkan copy and fill commands require a `(vk::Buffer, offset)` pair rather than a bare address. `VulkanDevice` owns two `BufferTable` instances of fixed capacity (`VulkanDeviceOptions::buffer_table_capacity`):

- `device.device_buffers()`: maps 64-bit GPU virtual address ranges from `VulkanDeviceMemory` slabs and `ExternalVulkanBuffer` imports to their `vk::Buffer`.
- `device.host_buffers()`: maps 64-bit host virtual address ranges from `VulkanPinnedHost` slabs to their `vk::Buffer`, letting callers distinguish persistently mapped pinned host pointers from unpinned host pointers in one lock-free lookup.

Each `BufferTable` slot stores four `AtomicU64` fields (`seq`, `base`, `size`, `buffer`). Writers (`insert`, `remove`) serialize behind a cold `LifecycleMutex`; readers (`lookup`) take no locks and perform zero atomic writes, making `lookup` safe inside a `HotScope`.

Arrows in this sequence diagram show the per-slot seqlock protocol between a cold writer and a concurrent hot-path reader.

```mermaid
sequenceDiagram
    participant Writer as "Cold writer (insert / remove under LifecycleMutex)"
    participant Slot as "BufferTable Slot (seq, base, size, buffer)"
    participant Reader as "Hot reader (lookup, lock-free)"

    Writer->>Slot: "seq.store(s + 1, Relaxed) [odd: write in progress]"
    Writer->>Slot: "fence(Release)"
    Writer->>Slot: "store base, size, buffer (Relaxed)"
    Writer->>Slot: "seq.store(s + 2, Release) [even: stable snapshot]"
    Writer->>Slot: "update high_water (Release) on first use of slot"

    Reader->>Slot: "hw = high_water.load(Acquire); scan 0..hw"
    loop "until consistent even snapshot"
        Reader->>Slot: "s1 = seq.load(Acquire); retry if (s1 & 1) != 0"
        Reader->>Slot: "load base, size, buffer (Relaxed)"
        Reader->>Slot: "fence(Acquire); s2 = seq.load(Relaxed)"
        Note over Reader: "Accept (base, size, buffer) only when s1 == s2"
    end
    Reader-->>Reader: "If [addr, addr + bytes) fits in [base, base + size), return Some(BufferRegion)"
```

`BufferTable::insert` refuses `size == 0`, null `vk::Buffer`, `u64` address overflow, overlapping ranges, or a full table with `VulkanError::Invalid` without mutating existing slots. `lookup(addr, bytes)` returns `Some(BufferRegion { buffer, offset, remaining })` when `[addr, addr + bytes)` lies completely within one active slot, or `None` otherwise.

## `StagingRing` chunk lifecycle

`StagingRing` provides a single-owner (`Send + Sync`, all mutators take `&mut self`), persistently mapped `HOST_VISIBLE | HOST_COHERENT` (preferring `HOST_CACHED`) staging buffer sliced into `chunk_count` fixed chunks of `chunk_bytes` bytes (`StagingRingOptions`). When `with_device_address` is enabled, the backing buffer also enables `SHADER_DEVICE_ADDRESS` so every `StagingChunk` exposes `device_addr()`.

At construction, `StagingRing::new` allocates one `Arc<StagingBacking>`, pre-clones one `Arc` per chunk into a bounded `PlainQueue` (`free`), and creates a matching bounded `PlainQueue` (`in_flight`). Hot-path operations (`try_acquire`, `release_now`, `release_on_retire`, `reclaim`) move those pre-cloned `Arc` handles between the two `PlainQueue`s with zero atomics, zero locks, and zero blocking waits.

Arrows in this state diagram show how a single chunk slot moves through `StagingRing`.

```mermaid
stateDiagram-v2
    [*] --> FreeQueue: "StagingRing::new pre-populates chunk_count entries"

    FreeQueue --> CheckedOut: "try_acquire() -> Some(StagingChunk)"
    FreeQueue --> FreeQueue: "try_acquire() -> None when empty (non-blocking backpressure)"

    CheckedOut --> FreeQueue: "release_now(chunk) [unused / recording rolled back]"
    CheckedOut --> InFlightQueue: "release_on_retire(seq, chunk) [submitted at monotonic seq]"

    InFlightQueue --> FreeQueue: "reclaim(completed_seq) or reclaim_from_semaphore(sem) [head seq <= completed]"
```

Key contracts of `StagingRing`:

- **Bounded backpressure, zero blocking:** When all `chunk_count` chunks are checked out or in flight, `try_acquire()` returns `None` immediately.
- **Refusal contract:** `release_on_retire` and `release_now` validate that `chunk` belongs to this ring (`Arc::ptr_eq`), has an active `in_use` index, and (for `release_on_retire`) has `seq >= last_retire_seq` while work is in flight. Any violation returns `Err((chunk, VulkanError::Invalid(_)))` with `chunk` and ring state untouched.
- **Non-blocking semaphore reclamation:** `unsafe fn reclaim_from_semaphore(semaphore)` reads `vkGetSemaphoreCounterValue` (non-blocking) and drains all head `in_flight` chunks with `seq <= completed` back to `free`, clearing `last_retire_seq` when `in_flight` empties.
- **Safe drop ordering:** Each `StagingChunk` holds its own `Arc<StagingBacking>`, so dropping `StagingRing` while a chunk is still checked out keeps the host mapping valid until the last chunk drops. Callers must retire submitted GPU transfers before dropping the ring and held chunks.

## External memory interop (`ExternalVulkanBuffer` and CUDA VMM)

`euhedral-memory` supports zero-copy sharing of device-local allocations between CUDA and Vulkan through platform-native opaque handles (`ShareableHandle`: `OwnedFd` on Unix, `OwnedHandle` on Windows).

Arrows in this sequence diagram show handle export, Vulkan import, table registration, and drop cleanup.

```mermaid
sequenceDiagram
    participant Caller as "Caller"
    participant CudaVmm as "cuda::Vmm (feature = cuda)"
    participant Import as "vulkan::import_external_memory"
    participant VkDev as "VulkanDevice (device_buffers)"

    Caller->>CudaVmm: "alloc_vmm(bytes) [exportable = true]"
    CudaVmm-->>Caller: "VmmBlock(ptr, size, handle)"
    Caller->>CudaVmm: "export_fd(&block)"
    CudaVmm-->>Caller: "ShareableHandle (OwnedFd / OwnedHandle)"

    Caller->>Import: "import_external_memory(&vk_device, handle, block.size)"
    Import->>VkDev: "vkCreateBuffer (ExternalMemoryBufferCreateInfo, BDA + TRANSFER + STORAGE)"
    Import->>VkDev: "vkAllocateMemory (ImportMemoryFdInfoKHR / ImportMemoryWin32HandleInfoKHR + Dedicated + DEVICE_ADDRESS)"
    Note over Import: "Unix: fd ownership transfers to Vulkan only if vkAllocateMemory succeeds"
    Note over Import: "Windows: Vulkan duplicates internally; OwnedHandle closes on return"
    Import->>VkDev: "vkBindBufferMemory + vkGetBufferDeviceAddress"
    Import->>VkDev: "device_buffers().insert(device_addr, bytes, buffer)"
    Import-->>Caller: "ExternalVulkanBuffer(addr, bytes, raw_buffer, raw_memory)"

    Note over Caller,VkDev: "Caller retires all Vulkan GPU work before dropping ExternalVulkanBuffer"
    Caller->>VkDev: "Drop ExternalVulkanBuffer -> device_buffers().remove(addr), vkDestroyBuffer, vkFreeMemory"
```

- **Feature checks:** `import_external_memory` rejects `bytes == 0` with `VulkanError::Invalid`, and returns `VulkanError::Unsupported` if `VK_KHR_external_memory_fd` (Unix) or `VK_KHR_external_memory_win32` (Windows) was not enabled on `VulkanDevice`.
- **Reverse direction:** An opaque handle exported from Vulkan can be imported into CUDA via `cuda::Device::import_fd`.
- **Table registration:** Because `ExternalVulkanBuffer` registers its `[addr, addr + bytes)` GPU virtual address in `device.device_buffers()`, any transfer or fill path that resolves addresses through `BufferTable` works identically on imported external buffers and native `VulkanDeviceMemory` blocks.

## Implementation anchors

- [src/vulkan/mod.rs](../../euhedral-memory/src/vulkan/mod.rs): module layout and public re-exports.
- [src/vulkan/device.rs](../../euhedral-memory/src/vulkan/device.rs): `SHARED_ENTRY`, `SHARED_INSTANCE`, `VULKAN_LIFECYCLE`, `VulkanDevice::open`, `VulkanDevice::from_raw`, feature probing, queue fetching, and non-blocking `Drop`.
- [src/vulkan/options.rs](../../euhedral-memory/src/vulkan/options.rs): `VulkanDeviceOptions`, `VulkanDeviceProperties::find_memory_type`, `VulkanRawDevice`, `select_queue_families`, and raw queue validation.
- [src/vulkan/alloc.rs](../../euhedral-memory/src/vulkan/alloc.rs): `VulkanDeviceMemory`, `VulkanPinnedHost`, `VulkanMemoryOptions`, and `VulkanSlabPool` (`SizeClassPool` + `MpscQueue` + `trim`).
- [src/vulkan/table.rs](../../euhedral-memory/src/vulkan/table.rs): `BufferTable` seqlock reader/writer and `BufferRegion`.
- [src/vulkan/staging.rs](../../euhedral-memory/src/vulkan/staging.rs): `StagingRing`, `StagingRingOptions`, `StagingChunk`, and `PlainQueue` recycling.
- [src/vulkan/external.rs](../../euhedral-memory/src/vulkan/external.rs): `ShareableHandle`, `ExternalVulkanBuffer`, and `import_external_memory` (Unix fd and Windows handle paths).
- [src/vulkan/error.rs](../../euhedral-memory/src/vulkan/error.rs): `VulkanError`, `classify`, and `is_device_lost`.
- [src/cuda/backends.rs](../../euhedral-memory/src/cuda/backends.rs): `Vmm`, `VmmBlock`, and `Vmm::export_fd`.
