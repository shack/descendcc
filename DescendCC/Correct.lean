module

public import DescendCC.ThreadSim
public import DescendCC.Host

/-!
# The compiler theorem

Assembles the end-to-end theorem from the pieces, using the composition lemmas
of the `Smallstep` framework:

1. `hostSrc_forward`: the per-thread simulation gives a lock-step forward
   simulation between the sequential semantics of source and target.
2. It becomes a backward simulation because the source is receptive and the
   sequential target semantics is determinate (`ForwardSimulation.toBackward`).
3. It composes with the parallel layer `host_backward`
   (`BackwardSimulation.trans`).

Only the glue is proved here; the pieces are proved in the other modules.
-/

@[expose] public section

namespace SPMD

open Smallstep

variable {Loc Val : Type} [DecidableEq Loc]

/-- Source and compiled host programs: launches related thread by thread. -/
inductive CmdRel {L₁ L₂ : ThreadLang Loc Val} (S : ThreadSim L₁ L₂) : Cmd L₁ → Cmd L₂ → Prop
  | launch {bs₁ bs₂} : Smallstep.Forall₂ (Smallstep.Forall₂ S.R) bs₁ bs₂ →
      CmdRel S (.launch bs₁) (.launch bs₂)
  | output {l} : CmdRel S (.output l) (.output l)

/-- The sequential layer: a lock-step forward simulation, from
`kernelSeq_of_threadSim`. -/
theorem hostSrc_forward {L₁ L₂ : ThreadLang Loc Val} (S : ThreadSim L₁ L₂)
    (m₀ : Mem Loc Val) {p₁ : List (Cmd L₁)} {p₂ : List (Cmd L₂)}
    (hp : Smallstep.Forall₂ (CmdRel S) p₁ p₂) :
    ForwardSimulation (hostSrc L₁ m₀ p₁) (hostSrc L₂ m₀ p₂) := by
  refine ⟨FSim.ofStep (fun s₁ s₂ => s₁.1 = s₂.1 ∧ Smallstep.Forall₂ (CmdRel S) s₁.2 s₂.2)
    ?_ ?_ ?_⟩
  · rintro s₁ rfl
    exact ⟨(m₀, p₂), rfl, rfl, hp⟩
  · rintro ⟨m, c₁⟩ ⟨m', c₂⟩ r ⟨-, hc⟩ (hf : c₁ = [])
    subst hf
    cases hc
    rfl
  · rintro ⟨m, c₁⟩ t ⟨m₁, c₁'⟩ hst ⟨m', c₂⟩ ⟨hm, hc⟩
    simp only at hm
    subst hm
    cases hst with
    | launch hk =>
      cases hc with
      | cons hr hc =>
        cases hr with
        | launch hR => exact ⟨(m₁, _), .launch (kernelSeq_of_threadSim S hR hk), rfl, hc⟩
    | output =>
      cases hc with
      | cons hr hc =>
        cases hr with
        | output => exact ⟨(m, _), .output, rfl, hc⟩

/-- **The end-to-end theorem**: every behaviour of the compiled program running
on the (modelled) GPU improves on a behaviour of the source program. -/
theorem end_to_end {L₁ L₂ : ThreadLang Loc Val} (S : ThreadSim L₁ L₂) (hL₂ : L₂.WellBehaved)
    (m₀ : Mem Loc Val) {p₁ : List (Cmd L₁)} {p₂ : List (Cmd L₂)}
    (hp : Smallstep.Forall₂ (CmdRel S) p₁ p₂) :
    BackwardSimulation (hostSrc L₁ m₀ p₁) (hostTgt L₂ m₀ p₂) :=
  ((hostSrc_forward S m₀ hp).toBackward (hostSrc_receptive L₁ m₀ p₁)
      (hostSrc_determinate L₂ hL₂ m₀ p₂)).trans
    (hostTgt_singleEvents L₂ m₀ p₂) (host_backward L₂ hL₂ m₀ p₂)

end SPMD

end
