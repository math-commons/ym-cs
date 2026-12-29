import SchurLayerRay
import MovingHaar
/-!
# Regularity of the actual moving high offset on a full real neighborhood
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

open scoped ContDiff
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {m H R K : ℝ} {s₁ s₂ : Scale l m H}
  (motion : Move s₁ s₂ R K t c ε δ B E U)

include motion in
theorem moving_offset (X : Modes l M) :
    ∃ g : (AngleSlot M → ℝ) → Space2 l M, ContDiffAt ℝ ω g 0 ∧
      ∀ u, ‖u‖ ≤ c → ∀ W : CoreForm E t u, g u = offset W ε X := by
  obtain ⟨_,d,_,_,_,_,_,_,_,_,_,V,_,_,_,_,_,_,pr,core,gate,cover,margin,_,
     _,spec,pos,_⟩ := motion.data
  let x : Slot l M → ℝ := fun i => X i.1 i.2
  refine ⟨fun u => readHigh V t ε u x,?_,?_⟩
  · have u : ‖(0 : AngleSlot M → ℝ)‖ < 1 := by simp
    have q := (gate.inside u.le).trans_lt u
    apply vector_at
    apply contDiffAt_pi.mpr
    intro i
    refine contDiffAt_const.mul (ContDiffAt.sum fun j _ => ?_)
    exact (Germ.real ((YMCS.SeriesGradient.analytic_eval (V i j) q).comp 0 (gate.regular u))).mul contDiffAt_const
  intro u hu W
  have sm := hu.trans_lt margin
  have hw := unit_box ((gate.inside (sm.trans cover.2.1).le).trans (sm.trans cover.2.1).le)
  have e := root_readback gate cover core sm pr spec pos hw W
  exact high_agrees hw _ e

#print axioms moving_offset

end YMCS.Curvature.Block
