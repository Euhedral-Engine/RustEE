# GPU and Memory Benchmarks

Pinned host-device PCIe transfer rates, CUDA and Vulkan allocation/free latencies, cross-API memory
import/export costs, and busy-device driver stall behavior measured on an NVIDIA GeForce RTX 5090
using `euhedral-memory`'s `copy_rate` and `alloc_sweep` benchmark programs under full-machine
exclusion.

Highlights on this machine (commit `fd6bcd153bd8`, RTX 5090 PCIe Gen 5 x16, driver `615.71.09`):

- **Pinned PCIe copy rates (`copy_rate`, 1 GiB/direction, p50 of 5):**
  - `cuMemHostRegister` over huge pages (`MADV_HUGEPAGE`) reaches **35.9 GB/s** H2D, **36.1 GB/s**
    D2H, and **50.7 GB/s** bidirectional -- ~35% faster unidirectional than `cuMemHostAlloc`
    (**26.5 GB/s** H2D, **26.7 GB/s** D2H, **43.1 GB/s** bidirectional) or small-page registration
    (**26.4 GB/s** H2D, **25.8 GB/s** D2H, **42.6 GB/s** bidirectional), at a higher initial pin
    cost (2,814 ms vs 183 ms / 217 ms per GiB).
- **Busy-device driver stalls (`alloc_sweep`, unrelated CUDA kernel 189.8 ms / Vulkan 133.0 ms):**
  - Synchronous CUDA calls (`cuMemAlloc`+`cuMemFree`, `cuMemFree`, `cuMemFreeHost`, and dropping a
    CUDA import of a Vulkan-exported allocation) stall **159-169 ms** behind unrelated CUDA work on
    another stream.
  - CUDA VMM (`cuMemCreate` / `cuMemRelease`: **193 us** alloc, **67 us** free) and stream-ordered
    async (`cuMemAllocAsync`+`cuMemFreeAsync`: **12 us**) do not stall behind unrelated GPU work.
- **Device-to-device copy throughput (`alloc_sweep`, 100 MiB, p50 of 10):** **771.0 GB/s** on CUDA,
  **487.9 GB/s** on native Vulkan, and **488.5 GB/s** on Vulkan over imported CUDA VMM memory (no
  cross-API throughput penalty).

All results apply only to this machine, GPU, driver, operating system, toolchain, and commit.

[Test system](#test-system) | [Pinned copy rates](#pinned-host-device-copy-rates) | [Allocation and stall sweep](#cuda-and-vulkan-allocation-sweep) | [Reproducing](#reproducing-the-benchmarks)

## Test system

| Config | Value |
|:-------|:------|
| Host | Desktop workstation (single socket, 1 NUMA node) |
| Operating system | Ubuntu 26.04.1 LTS (Linux `7.0.0-44-generic` x86_64) |
| Processor | Intel Core i9-14900K (24 physical cores / 32 logical CPUs) |
| Host memory | 61 GiB RAM |
| GPU | NVIDIA GeForce RTX 5090 (32,607 MiB VRAM) |
| PCIe link | PCIe Gen 5 x16 (current Gen 5 x16) |
| NVIDIA driver | `615.71.09` |
| CUDA VMM granularity | 2,048 KiB (2 MiB) |
| Rust toolchain | `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, LLVM 23.1.1 |
| Release profile | `cargo build --release -p euhedral-memory --features cuda` (`lto = "fat"`, `codegen-units = 1`) |
| Isolation | Full-machine exclusion via `system-run --system` (`system-arbiter`) |
| Commit | `fd6bcd153bd8c891a063de9d8ea3a77419c634fe` |
| Date | 2026-12-15 |

## Pinned host-device copy rates

Source: [`euhedral-memory/examples/copy_rate.rs`](../euhedral-memory/examples/copy_rate.rs)

Compares three ways of pinning 1 GiB of host memory:

- `Driver`: `cuMemHostAlloc` (driver-managed pinned memory).
- `RegisteredHuge`: anonymous `mmap` + `madvise(MADV_HUGEPAGE)` + `cuMemHostRegister`.
- `RegisteredSmall`: anonymous `mmap` (4 KiB pages) + `cuMemHostRegister`.

Each configuration transfers 1 GiB per direction (`htod`, `dtoh`, and `both` simultaneously on
separate stream groups) using copy chunk sizes of 2, 8, 32, and 128 MiB across 1, 2, or 4 streams,
reporting the median (p50 of 5 runs) in GB/s (`both` is the sum of both directions).

### Summary

| Host pinning method | 1 GiB pin time (ms) | H2D range (GB/s) | Peak H2D (GB/s) | D2H range (GB/s) | Peak D2H (GB/s) | Bidirectional range (GB/s) | Peak bidirectional (GB/s) |
|:--------------------|--------------------:|-----------------:|----------------:|-----------------:|----------------:|---------------------------:|--------------------------:|
| `Driver` (`cuMemHostAlloc`) | 183 | 25.7 - 26.5 | 26.5 | 25.9 - 26.7 | 26.7 | 39.1 - 43.1 | 43.1 |
| `RegisteredHuge` (`MADV_HUGEPAGE`) | 2,814 | 34.5 - 35.9 | 35.9 | 35.8 - 36.1 | 36.1 | 42.1 - 50.7 | 50.7 |
| `RegisteredSmall` (4 KiB pages) | 217 | 25.9 - 26.4 | 26.4 | 25.3 - 25.8 | 25.8 | 39.0 - 42.6 | 42.6 |

<details>
<summary>Full copy_rate sweep (all chunk sizes and stream counts, GB/s p50 of 5)</summary>

| Host | Direction | 2 MiB (1/2/4 str) | 8 MiB (1/2/4 str) | 32 MiB (1/2/4 str) | 128 MiB (1/2/4 str) |
|:-----|:----------|------------------:|------------------:|-------------------:|--------------------:|
| `Driver` | `htod` | 25.7 / 26.3 / 26.2 | 26.1 / 26.3 / 26.2 | 26.2 / 26.1 / 26.3 | 26.3 / 26.2 / 26.5 |
| `Driver` | `dtoh` | 26.4 / 26.7 / 26.7 | 26.5 / 26.6 / 26.6 | 26.4 / 26.3 / 26.3 | 26.2 / 26.0 / 25.9 |
| `Driver` | `both` | 42.9 / 42.9 / 42.9 | 43.1 / 43.1 / 43.0 | 42.9 / 42.7 / 42.9 | 39.5 / 39.2 / 39.1 |
| `RegisteredHuge` | `htod` | 35.9 / 35.7 / 35.8 | 35.3 / 35.6 / 35.5 | 35.2 / 35.4 / 35.6 | 34.7 / 34.5 / 34.6 |
| `RegisteredHuge` | `dtoh` | 35.8 / 36.0 / 36.0 | 36.0 / 36.0 / 36.1 | 36.1 / 36.0 / 36.0 | 35.9 / 35.8 / 35.8 |
| `RegisteredHuge` | `both` | 50.4 / 50.4 / 50.4 | 50.7 / 50.7 / 50.7 | 45.5 / 47.7 / 47.9 | 42.3 / 42.1 / 42.1 |
| `RegisteredSmall` | `htod` | 26.1 / 26.3 / 26.4 | 26.1 / 26.1 / 26.1 | 26.0 / 26.0 / 26.0 | 25.9 / 26.0 / 26.0 |
| `RegisteredSmall` | `dtoh` | 25.5 / 25.8 / 25.8 | 25.6 / 25.6 / 25.7 | 25.6 / 25.5 / 25.4 | 25.4 / 25.3 / 25.3 |
| `RegisteredSmall` | `both` | 42.5 / 42.5 / 42.5 | 42.6 / 42.6 / 42.6 | 42.4 / 42.4 / 42.5 | 39.7 / 39.7 / 39.0 |

</details>

## CUDA and Vulkan allocation sweep

Source: [`euhedral-memory/examples/alloc_sweep.rs`](../euhedral-memory/examples/alloc_sweep.rs)

### Busy-device driver stalls

Measures median latency (us, p50) of each allocation or free call while the GPU is idle versus
while unrelated long-running work executes on another CUDA stream (`busy_cuda_total_us = 189,822 us`)
or on the Vulkan queue (`busy_vulkan_total_us = 133,024 us`).

| Call | Idle (us) | Busy CUDA (us) | Busy Vulkan (us) | Stalls on busy CUDA? |
|:-----|----------:|---------------:|-----------------:|:---------------------|
| `cuMemAlloc` + `cuMemFree` (1 MiB) | 51 | 169,133 | 202 | Yes (~169 ms) |
| `cuMemFree` (64 MiB) | 36 | 168,934 | 58 | Yes (~169 ms) |
| `cuMemHostAlloc` (64 MiB) | 12,971 | 14,436 | 14,093 | No |
| `cuMemFreeHost` (64 MiB) | 2,970 | 159,321 | 3,018 | Yes (~159 ms) |
| `vmm alloc` (64 MiB) | 119 | 193 | 127 | No |
| `vmm free` (64 MiB) | 37 | 67 | 56 | No |
| `cuda import drop (vk-exported)` (64 MiB) | 19 | 168,706 | 39 | Yes (~169 ms) |
| `cuMemAllocAsync` + `cuMemFreeAsync` (64 MiB) | 0 | 12 | 21 | No |
| `vkAllocateMemory` (64 MiB) | 352 | 555 | 482 | No |
| `vkFreeMemory` (64 MiB) | 401 | 464 | 220 | No |

### Copy throughput (100 MiB, p50 of 10 runs)

| Path | Throughput (GB/s) |
|:-----|------------------:|
| `cuda.h2d.pinned` | 26.5 |
| `cuda.d2h.pinned` | 25.4 |
| `cuda.d2d` | 771.0 |
| `vulkan.d2d.native` | 487.9 |
| `vulkan.d2d.imported_cuda_vmm` | 488.5 |

### Cross-API import/export (us p50)

CUDA VMM (POSIX fd) imported into Vulkan (`all_bound = true` across all sizes; optimal-tiling image
`prefers_dedicated` flips to `true` at 68 MiB and above):

| Size | `vmm_alloc+export` (us) | `vk_import` (us) | `buffer_bind` (us) | `prefers_dedicated` (ext / native) |
|:-----|------------------------:|-----------------:|-------------------:|:-----------------------------------|
| 256 B | 40.0 | 32.4 | 0.1 | false / false |
| 4 KiB | 40.1 | 32.4 | 0.1 | false / false |
| 64 KiB | 39.9 | 32.3 | 0.1 | false / false |
| 1 MiB | 39.9 | 32.4 | 0.1 | false / false |
| 16 MiB | 54.1 | 90.4 | 0.1 | false / false |
| 68 MiB | 150.4 | 312.2 | 0.2 | true / true |
| 74 MiB | 161.4 | 335.6 | 0.2 | true / true |
| 96 MiB | 202.3 | 429.6 | 0.2 | true / true |

Vulkan dedicated exportable buffer (POSIX fd) imported into CUDA:

| Size | `vk_alloc_export` (us) | `vk_get_fd` (us) | `cu_import_map` (us) | `cu_unmap_destroy` (us) | `vk_free` (us) |
|:-----|-----------------------:|-----------------:|---------------------:|------------------------:|---------------:|
| 256 B | 20.4 | 10.6 | 31.4 | 16.3 | 23.9 |
| 4 KiB | 20.3 | 10.5 | 31.3 | 16.3 | 23.8 |
| 64 KiB | 20.4 | 10.5 | 31.3 | 16.4 | 23.8 |
| 1 MiB | 21.9 | 10.6 | 31.6 | 16.7 | 25.4 |
| 16 MiB | 30.9 | 10.7 | 31.5 | 16.8 | 33.3 |
| 68 MiB | 58.1 | 11.3 | 47.5 | 17.2 | 64.8 |
| 74 MiB | 59.7 | 11.2 | 56.6 | 16.9 | 66.1 |
| 96 MiB | 63.7 | 11.7 | 84.8 | 17.1 | 76.8 |

### Allocation and free latency (selected sizes, pair mode, us p50)

Pair mode allocates and frees one buffer immediately per iteration (churn). Batch mode keeps K
allocations live before freeing them all (included in the full CSV below).

| Method | 4 KiB (alloc / free) | 1 MiB (alloc / free) | 16 MiB (alloc / free) | 68 MiB (alloc / free) | 96 MiB (alloc / free) |
|:-------|---------------------:|---------------------:|----------------------:|----------------------:|----------------------:|
| `cu.memalloc` | 18.3 / 16.6 | 18.3 / 16.5 | 32.4 / 19.7 | 118.5 / 31.4 | 165.0 / 37.6 |
| `cu.async` | 0.2 / 0.2 | 0.2 / 0.2 | 0.2 / 0.2 | 0.2 / 0.2 | 0.2 / 0.2 |
| `cu.vmm` | 26.9 / 21.0 | 27.0 / 21.2 | 38.5 / 24.1 | 124.8 / 36.3 | 171.3 / 42.6 |
| `cu.vmm+fd` | 42.6 / 20.2 | 42.5 / 20.4 | 54.0 / 23.3 | 140.4 / 35.8 | 186.9 / 41.9 |
| `cu.hostalloc` | 324.6 / 109.0 | 324.5 / 108.4 | 2,704.7 / 747.0 | 13,431.3 / 3,169.3 | 18,100.9 / 4,307.3 |
| `cu.pinned.cached` | 0.0 / 0.0 | 0.0 / 0.0 | 0.0 / 0.0 | 0.0 / 0.0 | 0.0 / 0.0 |
| `vk.buffer.device` | 29.1 / 32.0 | 30.8 / 33.5 | 117.2 / 182.6 | 370.8 / 407.8 | 512.6 / 472.9 |
| `vk.allocmem.device` | 29.1 / 31.9 | 30.6 / 33.4 | 115.7 / 181.7 | 378.6 / 408.2 | 523.1 / 478.2 |
| `vk.buffer.export.dedicated` | 19.8 / 23.6 | 21.3 / 25.1 | 29.8 / 32.4 | 63.5 / 61.2 | 75.5 / 51.1 |
| `vk.buffer.hostmapped` | 46.2 / 49.6 | 158.3 / 88.9 | 1,695.9 / 701.1 | 6,450.7 / 2,879.5 | 9,375.1 / 4,135.0 |
| `vk.image.optimal` | 44.5 / 32.0 | 47.9 / 33.7 | 154.8 / 186.4 | 486.9 / 412.2 | 666.6 / 477.6 |
| `suballoc.freelist` | 0.0 / 0.0 | 0.0 / 0.0 | 0.0 / 0.0 | 0.0 / 0.0 | 0.0 / 0.0 |

<details>
<summary>Full alloc_sweep pair and batch latency CSV (us, p50 and p99)</summary>

```csv
method,size,mode,alloc_p50,alloc_p99,free_p50,free_p99
cu.memalloc,256B,pair,18.3,20.5,16.5,18.2
cu.memalloc,256B,batch256,0.8,2.0,0.8,1.7
cu.memalloc,4KiB,pair,18.3,40.1,16.6,30.2
cu.memalloc,4KiB,batch256,0.5,1.3,0.5,0.8
cu.memalloc,64KiB,pair,18.6,22.9,16.8,20.9
cu.memalloc,64KiB,batch256,0.5,21.2,0.5,18.6
cu.memalloc,1MiB,pair,18.3,20.2,16.5,18.6
cu.memalloc,1MiB,batch128,19.4,24.1,17.6,20.2
cu.memalloc,16MiB,pair,32.4,32.6,19.7,21.1
cu.memalloc,16MiB,batch32,20.1,48.8,46.0,53.4
cu.memalloc,68MiB,pair,118.5,118.8,31.4,32.4
cu.memalloc,68MiB,batch12,20.9,116.0,143.7,150.0
cu.memalloc,74MiB,pair,128.5,128.8,32.8,34.2
cu.memalloc,74MiB,batch12,20.2,126.2,155.1,161.1
cu.memalloc,96MiB,pair,165.0,166.7,37.6,38.4
cu.memalloc,96MiB,batch12,21.2,162.7,196.4,204.3
cu.async,256B,pair,0.1,0.1,0.2,0.2
cu.async,256B,batch256,0.3,1.9,0.2,0.4
cu.async,4KiB,pair,0.2,0.2,0.2,0.2
cu.async,4KiB,batch256,0.3,0.4,0.2,0.3
cu.async,64KiB,pair,0.2,0.2,0.2,0.2
cu.async,64KiB,batch256,0.3,0.4,0.2,0.3
cu.async,1MiB,pair,0.2,0.2,0.2,0.2
cu.async,1MiB,batch128,0.3,22.0,0.2,0.4
cu.async,16MiB,pair,0.2,0.2,0.2,0.2
cu.async,16MiB,batch32,0.5,22.9,0.3,0.4
cu.async,68MiB,pair,0.2,0.2,0.2,0.2
cu.async,68MiB,batch12,0.3,58.5,0.3,0.4
cu.async,74MiB,pair,0.2,0.2,0.2,0.2
cu.async,74MiB,batch12,0.2,37.7,0.3,0.3
cu.async,96MiB,pair,0.2,0.2,0.2,0.2
cu.async,96MiB,batch12,0.2,65.7,0.2,0.3
cu.vmm,256B,pair,27.2,29.1,20.9,22.3
cu.vmm,256B,batch256,22.7,30.2,20.4,26.1
cu.vmm,4KiB,pair,26.9,37.4,21.0,24.7
cu.vmm,4KiB,batch256,21.1,28.6,20.6,23.5
cu.vmm,64KiB,pair,27.0,28.6,20.9,22.5
cu.vmm,64KiB,batch256,21.0,27.0,20.3,22.4
cu.vmm,1MiB,pair,27.0,28.6,21.2,22.8
cu.vmm,1MiB,batch128,20.3,25.0,20.1,25.2
cu.vmm,16MiB,pair,38.5,39.7,24.1,24.6
cu.vmm,16MiB,batch32,20.3,33.9,46.6,51.2
cu.vmm,68MiB,pair,124.8,125.3,36.3,38.0
cu.vmm,68MiB,batch12,21.3,122.8,144.7,161.0
cu.vmm,74MiB,pair,134.8,135.2,37.7,38.3
cu.vmm,74MiB,batch12,21.3,132.9,155.7,164.0
cu.vmm,96MiB,pair,171.3,171.8,42.6,46.4
cu.vmm,96MiB,batch12,21.7,168.3,197.5,205.3
cu.vmm+fd,256B,pair,42.7,47.6,20.1,22.6
cu.vmm+fd,256B,batch256,37.3,45.3,20.7,26.3
cu.vmm+fd,4KiB,pair,42.6,45.8,20.2,22.3
cu.vmm+fd,4KiB,batch256,37.2,45.9,20.4,25.3
cu.vmm+fd,64KiB,pair,42.6,45.8,20.1,22.0
cu.vmm+fd,64KiB,batch256,37.1,43.8,20.4,23.9
cu.vmm+fd,1MiB,pair,42.5,70.2,20.4,24.0
cu.vmm+fd,1MiB,batch128,36.7,42.7,20.4,26.1
cu.vmm+fd,16MiB,pair,54.0,55.8,23.3,24.9
cu.vmm+fd,16MiB,batch32,36.7,49.5,46.7,51.2
cu.vmm+fd,68MiB,pair,140.4,155.0,35.8,1659.9
cu.vmm+fd,68MiB,batch12,38.1,135.0,144.6,154.0
cu.vmm+fd,74MiB,pair,150.3,150.9,37.1,38.9
cu.vmm+fd,74MiB,batch12,37.3,147.3,156.0,162.6
cu.vmm+fd,96MiB,pair,186.9,205.2,41.9,577.4
cu.vmm+fd,96MiB,batch12,38.3,180.7,197.9,207.7
cu.hostalloc,256B,pair,326.2,362.7,109.4,147.5
cu.hostalloc,256B,batch256,1.1,2.5,1.2,1.7
cu.hostalloc,4KiB,pair,324.6,357.9,109.0,135.2
cu.hostalloc,4KiB,batch256,0.6,1.1,0.6,1.0
cu.hostalloc,64KiB,pair,325.2,357.7,108.8,128.1
cu.hostalloc,64KiB,batch256,0.7,448.9,0.6,114.1
cu.hostalloc,1MiB,pair,324.5,346.3,108.4,128.2
cu.hostalloc,1MiB,batch128,332.5,516.7,111.6,153.5
cu.hostalloc,16MiB,pair,2704.7,3231.6,747.0,1158.9
cu.hostalloc,16MiB,batch32,3027.6,3667.8,908.0,1130.5
cu.hostalloc,68MiB,pair,13431.3,14024.9,3169.3,3456.1
cu.hostalloc,68MiB,batch12,13113.0,15663.5,3616.4,3796.9
cu.hostalloc,74MiB,pair,13645.8,14739.5,3324.0,3486.2
cu.hostalloc,74MiB,batch12,13750.0,16636.5,3950.0,4149.8
cu.hostalloc,96MiB,pair,18100.9,19336.9,4307.3,4456.0
cu.hostalloc,96MiB,batch12,16864.8,21242.8,4957.7,5696.3
cu.pinned.cached,256B,pair,0.0,0.0,0.0,0.0
cu.pinned.cached,256B,batch256,0.8,428.5,0.0,0.1
cu.pinned.cached,4KiB,pair,0.0,0.0,0.0,0.0
cu.pinned.cached,4KiB,batch256,0.0,0.0,0.0,0.0
cu.pinned.cached,64KiB,pair,0.0,0.0,0.0,0.0
cu.pinned.cached,64KiB,batch256,0.0,0.0,0.0,0.0
cu.pinned.cached,1MiB,pair,0.0,0.0,0.0,0.0
cu.pinned.cached,1MiB,batch128,1.7,441.8,0.0,0.2
cu.pinned.cached,16MiB,pair,0.0,0.0,0.0,0.0
cu.pinned.cached,16MiB,batch32,3136.1,5810.7,0.0,0.5
cu.pinned.cached,68MiB,pair,0.0,0.0,0.0,0.0
cu.pinned.cached,68MiB,batch12,19832.2,23485.8,0.0,0.3
cu.pinned.cached,74MiB,pair,0.0,0.0,0.0,0.0
cu.pinned.cached,74MiB,batch12,0.0,0.0,0.0,0.0
cu.pinned.cached,96MiB,pair,0.0,0.0,0.0,0.0
cu.pinned.cached,96MiB,batch12,0.0,0.0,0.0,0.0
vk.buffer.device,256B,pair,29.7,33.3,32.0,36.6
vk.buffer.device,256B,batch256,32.0,48.3,32.5,37.3
vk.buffer.device,4KiB,pair,29.1,30.9,32.0,34.3
vk.buffer.device,4KiB,batch256,31.7,48.3,32.1,36.2
vk.buffer.device,64KiB,pair,29.1,30.9,32.0,36.6
vk.buffer.device,64KiB,batch256,31.6,48.4,33.3,37.3
vk.buffer.device,1MiB,pair,30.8,32.7,33.5,35.7
vk.buffer.device,1MiB,batch128,46.3,53.7,36.6,40.0
vk.buffer.device,16MiB,pair,117.2,124.4,182.6,186.8
vk.buffer.device,16MiB,batch32,127.4,146.5,72.6,259.5
vk.buffer.device,68MiB,pair,370.8,378.9,407.8,418.0
vk.buffer.device,68MiB,batch12,390.5,406.1,334.3,623.8
vk.buffer.device,74MiB,pair,402.9,415.8,423.3,430.1
vk.buffer.device,74MiB,batch12,416.9,426.3,356.4,643.7
vk.buffer.device,96MiB,pair,512.6,1477.8,472.9,518.1
vk.buffer.device,96MiB,batch12,532.6,557.7,457.9,755.7
vk.allocmem.device,256B,pair,29.0,30.9,31.9,35.0
vk.allocmem.device,256B,batch256,31.4,47.2,33.4,39.1
vk.allocmem.device,4KiB,pair,29.1,31.1,31.9,34.0
vk.allocmem.device,4KiB,batch256,31.8,46.7,33.3,36.8
vk.allocmem.device,64KiB,pair,29.0,31.1,31.9,34.4
vk.allocmem.device,64KiB,batch256,31.6,45.2,32.1,36.7
vk.allocmem.device,1MiB,pair,30.6,32.4,33.4,35.3
vk.allocmem.device,1MiB,batch128,46.5,54.0,36.4,41.6
vk.allocmem.device,16MiB,pair,115.7,121.1,181.7,186.6
vk.allocmem.device,16MiB,batch32,125.2,141.7,72.2,251.1
vk.allocmem.device,68MiB,pair,378.6,388.1,408.2,415.2
vk.allocmem.device,68MiB,batch12,387.9,407.1,329.0,625.8
vk.allocmem.device,74MiB,pair,411.3,420.3,426.0,430.7
vk.allocmem.device,74MiB,batch12,423.1,726.3,361.7,651.5
vk.allocmem.device,96MiB,pair,523.1,531.0,478.2,488.5
vk.allocmem.device,96MiB,batch12,538.0,549.7,450.1,763.2
vk.buffer.export.dedicated,256B,pair,19.8,21.7,23.6,26.0
vk.buffer.export.dedicated,256B,batch256,21.2,29.4,23.1,27.5
vk.buffer.export.dedicated,4KiB,pair,19.8,22.7,23.6,27.8
vk.buffer.export.dedicated,4KiB,batch256,21.1,29.3,22.6,27.9
vk.buffer.export.dedicated,64KiB,pair,19.8,21.7,23.6,25.3
vk.buffer.export.dedicated,64KiB,batch256,21.2,28.5,22.8,28.0
vk.buffer.export.dedicated,1MiB,pair,21.3,23.4,25.1,26.9
vk.buffer.export.dedicated,1MiB,batch128,28.5,36.4,25.5,29.3
vk.buffer.export.dedicated,16MiB,pair,29.8,34.6,32.4,37.2
vk.buffer.export.dedicated,16MiB,batch32,36.0,45.6,27.1,42.0
vk.buffer.export.dedicated,68MiB,pair,63.5,66.5,61.2,65.3
vk.buffer.export.dedicated,68MiB,batch12,62.8,70.8,45.9,73.2
vk.buffer.export.dedicated,74MiB,pair,64.3,69.5,43.7,60.9
vk.buffer.export.dedicated,74MiB,batch12,69.7,77.6,47.4,67.1
vk.buffer.export.dedicated,96MiB,pair,75.5,81.9,51.1,60.9
vk.buffer.export.dedicated,96MiB,batch12,81.1,87.5,47.1,74.5
vk.buffer.hostmapped,256B,pair,46.3,52.9,49.7,56.5
vk.buffer.hostmapped,256B,batch256,49.1,61.2,51.6,61.2
vk.buffer.hostmapped,4KiB,pair,46.2,53.4,49.6,56.0
vk.buffer.hostmapped,4KiB,batch256,49.2,59.1,51.7,58.3
vk.buffer.hostmapped,64KiB,pair,56.2,63.2,54.3,61.1
vk.buffer.hostmapped,64KiB,batch256,56.8,68.3,57.2,63.9
vk.buffer.hostmapped,1MiB,pair,158.3,180.9,88.9,99.9
vk.buffer.hostmapped,1MiB,batch128,130.9,200.2,100.3,130.4
vk.buffer.hostmapped,16MiB,pair,1695.9,2267.1,701.1,1459.0
vk.buffer.hostmapped,16MiB,batch32,1673.1,1887.2,771.8,949.5
vk.buffer.hostmapped,68MiB,pair,6450.7,8576.5,2879.5,3136.3
vk.buffer.hostmapped,68MiB,batch12,6543.6,7647.1,3451.6,3664.5
vk.buffer.hostmapped,74MiB,pair,7462.2,15804.2,3113.1,3411.6
vk.buffer.hostmapped,74MiB,batch12,7448.1,8424.1,3800.3,4212.0
vk.buffer.hostmapped,96MiB,pair,9375.1,9952.6,4135.0,5702.5
vk.buffer.hostmapped,96MiB,batch12,9423.5,10395.5,5014.0,5482.4
vk.image.optimal,256B,pair,44.5,47.3,32.0,34.7
vk.image.optimal,256B,batch256,45.5,59.2,32.7,38.0
vk.image.optimal,4KiB,pair,44.5,47.8,32.0,34.5
vk.image.optimal,4KiB,batch256,45.7,60.3,32.4,37.9
vk.image.optimal,64KiB,pair,44.7,48.6,32.1,35.9
vk.image.optimal,64KiB,batch256,45.7,65.4,33.7,37.7
vk.image.optimal,1MiB,pair,47.9,52.9,33.7,40.5
vk.image.optimal,1MiB,batch128,63.2,88.0,36.9,47.2
vk.image.optimal,16MiB,pair,154.8,165.2,186.4,205.0
vk.image.optimal,16MiB,batch32,163.3,188.6,72.2,263.0
vk.image.optimal,68MiB,pair,486.9,497.2,412.2,419.2
vk.image.optimal,68MiB,batch12,513.2,523.1,342.1,659.5
vk.image.optimal,74MiB,pair,528.8,536.2,423.8,428.4
vk.image.optimal,74MiB,batch12,558.0,620.2,365.3,662.9
vk.image.optimal,96MiB,pair,666.6,680.5,477.6,531.1
vk.image.optimal,96MiB,batch12,697.4,723.7,460.5,760.8
suballoc.freelist,256B,pair,0.0,0.0,0.0,0.0
suballoc.freelist,256B,batch256,0.0,0.0,0.0,0.1
suballoc.freelist,4KiB,pair,0.0,0.0,0.0,0.0
suballoc.freelist,4KiB,batch256,0.0,0.0,0.0,0.1
suballoc.freelist,64KiB,pair,0.0,0.0,0.0,0.0
suballoc.freelist,64KiB,batch256,0.0,0.0,0.0,0.1
suballoc.freelist,1MiB,pair,0.0,0.0,0.0,0.0
suballoc.freelist,1MiB,batch128,0.0,0.0,0.0,0.1
suballoc.freelist,16MiB,pair,0.0,0.0,0.0,0.0
suballoc.freelist,16MiB,batch32,0.0,0.0,0.0,0.1
suballoc.freelist,68MiB,pair,0.0,0.0,0.0,0.0
suballoc.freelist,68MiB,batch12,0.0,0.0,0.0,0.1
suballoc.freelist,74MiB,pair,0.0,0.0,0.0,0.0
suballoc.freelist,74MiB,batch12,0.0,0.0,0.0,0.0
suballoc.freelist,96MiB,pair,0.0,0.0,0.0,0.0
suballoc.freelist,96MiB,batch12,0.0,0.0,0.0,0.0
```

</details>

## Known limitations

- Both `copy_rate` and `alloc_sweep` are Unix-only programs (`mmap`, POSIX file descriptors).
- Transfer throughput depends on host motherboard PCIe topology, IOMMU configuration, transparent
  huge pages, GPU clocks, and NVIDIA driver version.
- Results apply only to this machine, GPU, driver, kernel, toolchain, and commit.

## Reproducing the benchmarks

Build the release examples with CUDA enabled:

```bash
mise exec -- cargo build --release -p euhedral-memory --features cuda \
  --example copy_rate --example alloc_sweep
```

Run both benchmarks alone on the machine (on this host, prefixed with
`system-run --system --mem 16G --est 300 --who <name> --`):

```bash
target/release/examples/copy_rate
target/release/examples/alloc_sweep
```
