import SchurLayerSolved
/-!
# A compatible orbit and matching offsets along entire signed cut paths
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

open Comparison

inductive SharedChain (l : ℕ+) (τ t c b δ η γ D : ℝ) (k : ℤ) :
    ℕ → {M : Shape} → ℝ → Schur.Cov M → (YMCS.Torus.Field M → ℝ) → Laws M → Prop where
  | start (M : Shape) (β : ℝ) (p : 0 < β) :
      SharedChain l τ t c b δ η γ D k 0 (M:=M) β (Schur.wilson M)
        (fun U => β * Torus.energy U) (Laws.start M β k)
  | next {n : ℕ} {M : Shape} {β ε : ℝ} {A P : YMCS.Torus.Field (fine l M) → ℝ}
      {C : Schur.Cov (fine l M)}
      (B : Branch l M β τ A) (E : Branch l M β τ P) {J : Laws (fine l M)}
      (U : Comparison.Window l M)
      (prev : SharedChain l τ t c b δ η γ D k n β C A J)
      (old : Solved τ (fine l M) β C A)
      (he : 0 < ε) (rad : ε ≤ δ) (sq : β*ε^2 = (l.val:ℝ))
      (hs : 0 ≤ heat τ ε) (cut : LayerCut t c b ε δ η γ D B E J U hs)
      (witness : Nonempty (CoreForm E t 0))
      (link : ∀ W : CoreForm E t 0, Matched (metric β C)
        (metric (β/l.val) (Schur.step l M τ C)) (fun y z => lowLift E y + offsetAt W ε z)) :
      SharedChain l τ t c b δ η γ D k (n+1) (β/l.val) (Schur.step l M τ C) B.output
        (J.out U.cut hs)

variable {F : YMCS.Torus.Field M → ℝ} {I : Laws M} {k : ℤ} {n : ℕ}

theorem cut_matching (path : CutPath l τ t c b δ η γ D k n β F I)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (hc : 0 ≤ c) (pos : 0 < β) :
    ∃ Q, SharedChain l τ t c b δ η γ D k n β Q F I ∧ Schur.Orbit τ M β Q ∧
      (Continuous F → Solved τ M β Q F) := by
  induction path with
  | start N a => exact ⟨_,.start N a pos,.start N pos,fun _ => .start N pos⟩
  | next B E U _ he rad step hs h ih =>
    obtain ⟨C,past,o,s⟩ := ih (lt_of_not_ge fun a =>
      pos.not_ge (div_nonpos_of_nonpos_of_nonneg a (Nat.cast_nonneg l.val)))
    have old := s (input_continuous h)
    exact ⟨_,.next B E U past old he rad step hs h (layer_form h hc)
      (matched_layer h old ht he step),.advance o hl,solves_output B old ht hl⟩

#print axioms cut_matching

end YMCS.Curvature.Block
