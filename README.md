# DescendCC

Towards a verified compiler from [Descend](https://descend-lang.org) to CUDA, in Lean.

Descend (Köpcke, Gorlatch, Steuwer, PLDI 2024) is an imperative GPU language in the style of Rust.
The programmer writes the parallelism explicitly (`sched`, `split`, `sync`), and an extended borrow checker rules out data races.
The paper gives syntax and typing rules, but no dynamic semantics, no soundness theorem and no correctness claim for code generation.

The goal is the CompCert-style theorem: if a Descend program does not go wrong, every behaviour of the compiled CUDA program is a behaviour of the Descend program.
Data races and barrier divergence count as going wrong.
That well-typed Descend programs do not go wrong is a separate theorem, which the compiler proof does not need.

## Building

The package depends only on Lean's core library.
Build it with

```sh
lake build
```

## Design

Descend is read per thread, the way the paper's code generator reads it: every thread runs the kernel body, `sched` binds the sub-resource the thread belongs to, `split` runs the part the thread is in, `sync` is a barrier, and code at block level runs in every thread.
The compiler then works thread by thread, and reordering of threads is confined to one theorem.

Both Descend and the emitted CUDA subset are given their kernel semantics by one generic definition over a per-thread language, so a data race means the same thing on both sides:

```
Descend core, per thread, run thread after thread; race = UB
   |  per-thread simulation: views -> index arithmetic,
   |  resource variables -> blockIdx/threadIdx, split -> if        ThreadSim
CUDA subset, same sequential run                                   KernelSeq
   |  proved once                                                  schedule_independence
CUDA subset, all interleavings                                     PStep
   |  trusted: printer to CUDA C++, nvcc, the GPU
```

Decisions built into the definitions:

- In the source, a kernel launch is one step, defined by a terminating, race-free run without barrier divergence.
  Otherwise there is no step and the program goes wrong.
  In particular a non-terminating kernel is undefined behaviour: a thread that loops before a race would hide that race from the sequential run, while on the GPU the racy value can make another thread fail.
- In the target, a launch unfolds into silent interleaved steps of all threads.
  This semantics is not deterministic, so the parallel layer is a backward simulation proved directly, with the bound from `schedule_independence` as the stuttering measure.
- Accesses from different blocks always conflict, since blocks never synchronise inside a kernel.
  Within a block, accesses conflict only between two barriers.
  Shared-memory locations carry the block index.
- Source and target use the same memory layout.

## Structure

- [`DescendCC/Smallstep.lean`](DescendCC/Smallstep.lean): the generic CompCert-style framework (namespace `Smallstep`): semantics with traces, behaviours, forward and backward simulations and their composition; a copy of `Mean/Correct.lean` from the `mean` project.
- [`DescendCC/Thread.lean`](DescendCC/Thread.lean): per-thread languages (`ThreadLang`), whose steps touch memory only through an `Access` label, and the conditions `WellBehaved` that the schedule-independence proof needs.
- [`DescendCC/Kernel.lean`](DescendCC/Kernel.lean): data races, the sequential thread-major semantics `KernelSeq`, and the interleaving semantics `PStep`.
- [`DescendCC/Determinism.lean`](DescendCC/Determinism.lean): the sequential semantics is deterministic (`KernelSeq.det`).
- [`DescendCC/ScheduleIndependence.lean`](DescendCC/ScheduleIndependence.lean): `schedule_independence`, which connects `KernelSeq` and `PStep`.
- [`DescendCC/ThreadSim.lean`](DescendCC/ThreadSim.lean): per-thread simulations `ThreadSim`, which a compiler pass provides, and their lifting to kernels `kernelSeq_of_threadSim`.
- [`DescendCC/Host.lean`](DescendCC/Host.lean): a minimal host language (launches and outputs) with a source semantics `hostSrc` and a target semantics `hostTgt` in the `Smallstep` framework, and the parallel layer `host_backward`.
- [`DescendCC/Correct.lean`](DescendCC/Correct.lean): the end-to-end theorem `end_to_end`, assembled with the framework's composition lemmas.

## Status

The framework is proved, with no `sorry`; `end_to_end` depends only on Lean's standard axioms.
What is missing is everything specific to Descend and CUDA (see the roadmap).

- `KernelSeq.det` and `hostSrc_determinate`: the sequential semantics is deterministic, so the target's host semantics is determinate as the framework requires.
- `kernelSeq_of_threadSim`: per-thread simulations lift to kernels.
  The target may take several steps per source step, and its log has no accesses that the source log lacks, so race freedom carries over.
- `schedule_independence`: from every state that an interleaving reaches, the sequential semantics still succeeds without races and reaches the same final memory.
  A thread step can be moved to the front of the sequential run, because race freedom makes everything that comes before it independent of it; a barrier step lets a waiting block enter its next epoch.
  Each step shortens the sequential run by one access or one barrier, which bounds the length of every interleaving.
- `host_backward`: the parallel layer, a backward simulation built from `schedule_independence`.
  The source takes its launch step when the target launches, and the target's device steps and its `join` stutter with a decreasing index.
- The glue: `hostSrc_forward`, `hostSrc_receptive`, `hostTgt_singleEvents` and `end_to_end`.

## Roadmap

1. ~~Prove the generic theorems~~ (done; they are independent of Descend and of CUDA).
2. Define the CUDA subset as a `ThreadLang`: thread and block indices, registers, loads and stores to global and shared arrays, `if`, bounded loops, `__syncthreads()`; prove it `WellBehaved`.
3. Define a Descend core and its per-thread semantics as a `ThreadLang`: places with views, references at run time, memory spaces, `sched`, `split`, `sync`.
4. Write the compiler and prove a `ThreadSim`: views become index arithmetic (one lemma per view), resource variables become `blockIdx`/`threadIdx`, `split` becomes a test on the thread index.
5. Replace the host language by Descend's host side (allocation, copies, launches built from kernel code, grid sizes and arguments) and write the printer to CUDA C++.

First fragment: one-dimensional grids of blocks and threads, integer arithmetic, global and shared memory, the views `group`, `take_left`, `take_right` and `reverse`, static `for` loops, `if`, `sched`, `split` and `sync` on blocks.

Left out at first, and why:

- Atomics: their return values depend on the schedule.
  Atomics whose result is unused (histograms) can be added later as a third kind of access that commutes with itself.
- Warp shuffles and warp-level `sync`.
- `unsafe` and inline CUDA, which have no semantics to verify against.
- Multi-dimensional grids, `forall`, and the views `transpose` and `map`.
- Floats are fine in principle, since Descend does not re-associate, but nvcc contracts `a*b+c` into FMA by default: compile with `-fmad=false` or model the contraction.

## References

- B. Köpcke, S. Gorlatch, M. Steuwer. [Descend: A Safe GPU Systems Programming Language](https://doi.org/10.1145/3656411). PLDI 2024.
- X. Leroy. [A formally verified compiler back-end](https://doi.org/10.1007/s10817-009-9155-4). JAR 2009. The framework in `DescendCC.Smallstep` follows CompCert's `Smallstep.v` and `Behaviors.v`.
- A. Betts et al. GPUVerify: a verifier for GPU kernels. OOPSLA 2012. Barrier semantics and the reduction to sequential reasoning.
- de Castelnau, Koehler, Charguéraud, Pit-Claudel. [Source-to-Source Transformations for GPU Code Generation](https://arxiv.org/abs/2605.13864). 2026. Proof-preserving transformations of GPU code (OptiGPU).
