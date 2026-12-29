import OrderSubstitute
import AssembledReference

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

lemma centered_angle {θ : ℝ} (a : LocalData B P G θ η) (i) :
    Starts 1 (P.angled i) := by
  obtain ⟨v,t,k⟩ := a
  have b : v 0 = 0 := tendsto_nhds_unique (continuousAt_const.tendsto (x := (0:ℝ)))
    (t.comp (tendsto_const_nhds (x := 0)))
  have e := k.self_of_nhds.1 i
  have w : argument (0 : AngleSlot M → ℝ) (0 : Slot l M → ℝ) = 0 := by
    funext j; cases j <;> simp [argument]
  change evaluateReal (P.angled i) ((1/4:ℝ) • argument 0 0) = (v 0 i:ℂ) at e
  rw [w,smul_zero,b,Pi.zero_apply,Complex.ofReal_zero] at e
  intro m h
  rw [degree_count] at h
  have f := (Finsupp.degree_eq_zero_iff m).mp (by omega)
  subst m
  exact (Ward.Scalar.at_zero (P.angled i)).symm.trans e

theorem inherited_order {θ : ℝ} (a : LocalData B P G θ η) (y) :
    Starts 5 (inherited P.angled G y) := by
  apply Starts.times
  apply starts_sum
  intro i _
  exact (order_cut (G i) 5).substitute (centered_angle B P G a)

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
