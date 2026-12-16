module

public import DescendCC.Smallstep

/-!
# Threads

The code of one GPU thread, as a labelled transition system (`ThreadLang`).
Both Descend, read per thread, and the CUDA subset the compiler emits are
instances.

A step touches memory only through its label, an `Access`; a read names the
value it read.  So what a thread does is determined by the values it reads,
which is what the schedule-independence proof in `DescendCC.Kernel` relies on.
-/

@[expose] public section

namespace SPMD

/-- The memory effect of one thread step.  A read names the value it read. -/
inductive Access (Loc Val : Type) where
  | nop
  | read (l : Loc) (v : Val)
  | write (l : Loc) (v : Val)

namespace Access

variable {Loc Val : Type}

/-- The location touched, if any. -/
def loc? : Access Loc Val → Option Loc
  | nop => none
  | read l _ => some l
  | write l _ => some l

def isWrite : Access Loc Val → Bool
  | write _ _ => true
  | _ => false

/-- The access as a list: empty for `nop`. -/
def toList : Access Loc Val → List (Access Loc Val)
  | nop => []
  | a => [a]

/-- Two accesses that can arise from the same thread state: same kind and
location, and writes also write the same value. -/
def SameShape : Access Loc Val → Access Loc Val → Prop
  | nop, nop => True
  | read l _, read l' _ => l = l'
  | write l v, write l' v' => l = l' ∧ v = v'
  | _, _ => False

end Access

/-- Memories map locations to values.  Shared memory is not special here: its
locations carry the block index, so different blocks never share them. -/
abbrev Mem (Loc Val : Type) := Loc → Val

def Mem.update {Loc Val : Type} [DecidableEq Loc] (m : Mem Loc Val) (l : Loc) (v : Val) :
    Mem Loc Val :=
  fun l' => if l' = l then v else m l'

/-- The code of one thread, as a labelled transition system. -/
structure ThreadLang (Loc Val : Type) where
  /-- Thread-local state: control, registers, block and thread index. -/
  Local : Type
  step : Local → Access Loc Val → Local → Prop
  /-- `barrier c c'`: `c` waits at a block barrier, `c'` continues after it. -/
  barrier : Local → Local → Prop
  done : Local → Prop

variable {Loc Val : Type} [DecidableEq Loc]

/-- `a` can happen in memory `m`: a read must see the current value. -/
def Access.Allowed (m : Mem Loc Val) : Access Loc Val → Prop
  | .read l v => m l = v
  | _ => True

/-- The memory after `a`. -/
def Access.apply (m : Mem Loc Val) : Access Loc Val → Mem Loc Val
  | .write l v => Mem.update m l v
  | _ => m

namespace ThreadLang

variable (L : ThreadLang Loc Val)

/-- What the schedule-independence proof needs from a thread language. -/
structure WellBehaved : Prop where
  /-- Steps from one state make the same kind of access to the same location,
  and reach the same state if they read the same value. -/
  determ : ∀ {c a₁ c₁ a₂ c₂}, L.step c a₁ c₁ → L.step c a₂ c₂ →
    a₁.SameShape a₂ ∧ (a₁ = a₂ → c₁ = c₂)
  /-- A thread never blocks on memory: it can read any value. -/
  receptive : ∀ {c l v c₁} (v' : Val), L.step c (.read l v) c₁ → ∃ c₂, L.step c (.read l v') c₂
  barrier_determ : ∀ {c c₁ c₂}, L.barrier c c₁ → L.barrier c c₂ → c₁ = c₂
  /-- Waiting and finished threads do not step; finished threads do not wait. -/
  barrier_nostep : ∀ {c c' a c₁}, L.barrier c c' → ¬ L.step c a c₁
  done_nostep : ∀ {c a c₁}, L.done c → ¬ L.step c a c₁
  done_nobarrier : ∀ {c c'}, L.done c → ¬ L.barrier c c'

/-- `L.Run c acc c'`: the thread runs alone from `c` to `c'`, and the memory
accesses on the way, without the `nop`s, are `acc`. -/
inductive Run : L.Local → List (Access Loc Val) → L.Local → Prop
  | refl {c} : Run c [] c
  | step {c a c₁ acc c'} : L.step c a c₁ → Run c₁ acc c' → Run c (a.toList ++ acc) c'

end ThreadLang

end SPMD

end
