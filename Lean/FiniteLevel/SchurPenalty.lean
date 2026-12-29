import SchurCompletion
/-!
# Polarizing the fluctuation square without an inverse on gauge zero modes
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

variable {X Y : Type*} {q : X → X → ℝ} {p : Y → Y → ℝ}
variable {E H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable {R : Y → H → X} {P : X → Y} {c : X → Y → X → Y → ℝ}

/-- The residual penalty is a bilinear pairing of the prediction errors. -/
structure Completion (q : X → X → ℝ) (p : Y → Y → ℝ) (R : Y → H → X)
    (P : X → Y) (c : X → Y → X → Y → ℝ) : Prop where
  symm : ∀ a b, q a b = q b a
  coarse : ∀ a b, p a b = p b a
  cancels : ∀ a z b, c a z b (P b) = 0
  covers : ∀ x, ∃ b, Same q b x ∧ ∀ y, ∃ h, R y h = b
  polarized : ∀ z k y h, q (R z k) (R y h) + c (R z k) z (R y h) y = p z y + ⟪h,k⟫

theorem Completion.matched (a : Completion q p R P c) : Matched q p R := by
  refine ⟨a.symm,a.coarse,fun x => ?_⟩
  obtain ⟨b,t,e⟩ := a.covers x
  obtain ⟨h,r⟩ := e (P b)
  refine ⟨P b,h,by rwa [r], fun z k => ?_⟩
  have v := a.polarized z k (P b) h
  rw [r,a.cancels,add_zero] at v
  rwa [r]

theorem Completion.extend (a : Completion q p R P c) (s : Split G E H)
    {B : E → Y} (u : Readout p B) :
    Readout q (fun z => R (B (s.low z)) (s.high z)) :=
  a.matched.extend s u

theorem Completion.gauge (a : Completion q p R P c) {y z : Y}
    (e : Same p y z) (h : H) : Same q (R y h) (R z h) :=
  a.matched.change e h

#print axioms Completion.matched
#print axioms Completion.extend
#print axioms Completion.gauge

end YMCS.Curvature.Block
