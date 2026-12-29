import SchurLayerMatch
/-!
# Propagate the same Schur orbit through arbitrary continuous branch outputs
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace


open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A P : YMCS.Torus.Field (fine l M) → ℝ}
variable {B : Branch l M β τ A} {E : Branch l M β τ P}
variable {t c b ε δ η γ D : ℝ} {J : Comparison.Laws (fine l M)} {U : Comparison.Window l M}
    {hs : 0 ≤ Comparison.heat τ ε} (h : LayerCut t c b ε δ η γ D B E J U hs)

theorem solves_output (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (ct : Continuous B.output) :
    Solved τ M (β/l.val) (Schur.step l M τ C) B.output := by
  obtain ⟨o,r,h,k⟩ := Slice.data old
  obtain ⟨q,hq,_,p⟩ := paired_near B k r o ht h
  obtain ⟨g,a⟩ := stationary_branch B r o ht h
  exact .step old ht hl B ct g a hq p

include h in
theorem input_continuous : Continuous A := by
  obtain ⟨_,s⟩ := h.solved
  exact (tower_properties (Slice.data s).2.1).2.1

include h in
theorem layer_form (hc : 0 ≤ c) : Nonempty (CoreForm E t 0) :=
  h.window.forms 0 (by simpa using hc)

variable {F : YMCS.Torus.Field M → ℝ} {I : Comparison.Laws M} {k : ℤ} {n : ℕ}

theorem path_solved (path : CutPath l τ t c b δ η γ D k n β F I)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (pos : 0 < β) (ct : Continuous F) :
    ∃ Q, Solved τ M β Q F := by
  induction path with
  | start N a => exact ⟨_,.start N pos⟩
  | next B E U _ _ _ _ _ h ih =>
    obtain ⟨_,s⟩ := ih (lt_of_not_ge fun a =>
      pos.not_ge (div_nonpos_of_nonpos_of_nonneg a (Nat.cast_nonneg l.val))) (input_continuous h)
    exact ⟨_,solves_output B s ht hl ct⟩

#print axioms solves_output
#print axioms input_continuous
#print axioms layer_form
#print axioms path_solved

end YMCS.Curvature.Block
