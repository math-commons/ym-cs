import AngularOutput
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

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable (p : 0 < t)
  (rr : ∀ z : Angular.R, Box z → Angular.undo (t • z) =
    YMCS.Ward.Link.rad (length (t • z)) • (t • z))
  (it : ConversionAt Angular.test (t/2) T) (ou : ConversionAt Angular.undo t U)
  (u : AngleSlot M → ℝ) (hu : Box u)

def enter (t : ℝ) (u : AngleSlot M → ℝ) := (1/2:ℝ) • (u + physical Angular.test (t/2) u)

include it in
lemma front_real (i : AngleSlot M) :
    evaluate (unitPoint u hu) (front T i) = (enter t u i:ℂ) := by
  rw [front,map_add,map_smul,half_reads _ hu,it _ hu,enter]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.real_smul,mul_add]

include it hu in
theorem enter_box (b : ∀ i, ‖T i‖ ≤ 1) : Box (enter t u) := by
  intro i
  have k : ‖evaluate (unitPoint u hu) (front T i)‖ ≤ 1 := by
    refine (contract _ _).trans ((norm_add_le _ _).trans ?_)
    have f := row_norm _ _ _ _ (half_bound (le_refl (0:ℝ)) 1 M) i
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [b i]
  rw [front_real it,Complex.norm_real,Real.norm_eq_abs] at k
  exact k

include p in
theorem enter_arg (e : Site M × Axis) :
    atField t (enter t u) e = Angular.test ((t/2) • assemble M u e) := by
  funext k
  change t * enter t u (e,k) = _
  rw [enter,Pi.smul_apply,smul_eq_mul,Pi.add_apply,physical]
  field_simp
  ring

theorem enter_field : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (N : Shape) (u : AngleSlot N → ℝ),
    Box u → Vacuum.lift (atField t (enter t u)) = fun e => put ((t/2) • assemble N u e) := by
  obtain ⟨b,hb,e⟩ := Metric.mem_nhds_iff.mp (put_limit.eventually Angular.back)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with t a d N u z
  have q : 0 < t := a
  funext j
  rw [Vacuum.lift,enter_arg q]
  apply e
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos q)]
  have g : ‖assemble N u j‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
    by rw [Real.norm_eq_abs]; exact z (j,k)
  exact lt_of_le_of_lt (mul_le_of_le_one_right (half_pos q).le g) (by linarith)

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
