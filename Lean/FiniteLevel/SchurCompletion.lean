import SchurReadout
/-!
# A matched prediction in one slot suffices for Gaussian reconstruction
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

/-- For each source one tree representative is enough. Pairing it with an
    arbitrary lifted field has no penalty term when its prediction is exact. -/
structure Matched (q : X → X → ℝ) (p : Y → Y → ℝ) (R : Y → H → X) : Prop where
  symm : ∀ a b, q a b = q b a
  coarse : ∀ a b, p a b = p b a
  fit : ∀ x, ∃ y h, Same q (R y h) x ∧
     ∀ z k, q (R z k) (R y h) = p z y + ⟪h,k⟫

variable {R : Y → H → X}

theorem Matched.change (w : Matched q p R) {y z : Y}
    (e : Same p y z) (h : H) : Same q (R y h) (R z h) := by
  intro x
  obtain ⟨a,b,t,l⟩ := w.fit x
  rw [w.symm, w.symm x, ← t (R y h), ← t (R z h), l, l]
  rw [w.coarse y, w.coarse z, e a]

theorem Matched.extend (w : Matched q p R) (s : Split G E H)
    {B : E → Y} (u : Readout p B) :
    Readout q (fun z => R (B (s.low z)) (s.high z)) := by
  intro x
  obtain ⟨y,h,t,l⟩ := w.fit x
  obtain ⟨v,a,b⟩ := u y
  obtain ⟨z,c,d⟩ := s.covers v h
  refine ⟨z,?_,fun r => ?_⟩
  · simpa only [c,d] using (w.change a h).trans t
  · rw [← t, l, b, s.inner, c, d]

#print axioms Matched.change
#print axioms Matched.extend

end YMCS.Curvature.Block
