import SchurLayerGerm
/-!
# Schur certificate for the actual high offset and the retained low center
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

def offsetAt (W : CoreForm E t 0) (ε : ℝ) (z : Space2 l M) :=
  filled (offset W ε z.ofLp)

theorem root_eq {F G : Space2 l M → ℝ} (w : Form F) (v : Form G) (e : v.op = w.op)
    (z : Space2 l M) : YMCS.HighForm.root v.symm z = YMCS.HighForm.root w.symm z := by
  cases v
  cases w
  dsimp at e
  subst e
  rfl

include h in
theorem link_at (pos : 0 < ε) (sq : β*ε^2 = (l.val:ℝ)) (W : CoreForm E t 0) :
    ∃ v : Form (Slice.bare l M τ (normalizedAction β A) 1 1), v.op = W.op ∧
      ∀ y z, lowLift E y + offsetAt W ε z = lowLift B y + highLift v z := by
  obtain ⟨v,e⟩ := accepted_high h W
  have b : 0 < β := pos_of_mul_pos_left (sq.symm ▸ (by positivity : (0:ℝ) < l.val))
    (sq_nonneg _)
  have step : Real.sqrt (l.val/β) = ε := by
    rw [← sq,mul_div_cancel_left₀ _ b.ne',Real.sqrt_sq pos.le]
  refine ⟨v,e,fun y z => ?_⟩
  rw [accepted_low h,high_offset,step,offsetAt,Slice.offset,Slice.offset,root_eq W v e]

include h in
theorem matched_layer (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (pos : 0 < ε) (sq : β*ε^2 = (l.val:ℝ)) (W : CoreForm E t 0) :
    Matched (metric β C) (metric (β/l.val) (Schur.step l M τ C))
      (fun y z => lowLift E y + offsetAt W ε z) := by
  obtain ⟨v,_,e⟩ := link_at h pos sq W
  rw [show (fun y z => lowLift E y + offsetAt W ε z) =
    (fun y z => lowLift B y + highLift v z) from funext fun y => funext (e y)]
  exact compact_match B old ht v

#print axioms root_eq
#print axioms link_at
#print axioms matched_layer

end YMCS.Curvature.Block
