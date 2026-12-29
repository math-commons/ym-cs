import PositionPair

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


namespace VacuumDensity
open Schur.Window Schur.Window.Density
variable {N : Shape} (D₁ : Schur.Cov N) (e f : Site N × Axis) (k : Axis)
    (u : AngleSlot N → ℝ) (hu : Box u)

def scalar := (Schur.Window.kernel D₁ (f.1-e.1) e.2 f.2).re / 2

def term : OutputSeries N :=
  scalar D₁ e f • (letters f k * letters e k)

def density : Dens N := fun x =>
  ∑ k, ∑ i, ∑ f, term D₁ (x,i) f k

include hu in
lemma term_read :
    evaluate (unitPoint u hu) (term D₁ e f k) =
      (↑(scalar D₁ e f * (u (f,k) * u (e,k))):ℂ) := by
  rw [term,map_smul,map_mul,letters,letters,letter_eval,letter_eval,mul_one,mul_one,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_mul]

include hu in
theorem read_density :
    SeriesGradient.total (density D₁) u =
      (↑(∑ k, ∑ e, ∑ f, scalar D₁ e f * (u (f,k) * u (e,k))):ℂ) := by
  simp only [SeriesGradient.total,density,eval_eq _ _ hu,map_sum,term_read _ _ _ _ _ hu]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type,Complex.ofReal_sum]

lemma value (hb : 0 < β) (p : 0 < b) (hc : Schur.Positive D₁) :
    (b^2)⁻¹ / (2*β) * form β D₁ (vel (atField b u)) =
      ∑ k, ∑ e, ∑ f, scalar D₁ e f * (u (f,k) * u (e,k)) := by
  rw [form,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [position hc hb,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [Vacuum.components,vel,color_algebra,atField,Pi.smul_apply,smul_eq_mul,
    Complex.conj_ofReal,← Complex.ofReal_mul,Complex.re_ofReal_mul,scalar]
  change (b^2)⁻¹ / (2*β) * (β * (b*u (f,k) * (b*u (e,k)) *
    (Schur.Window.kernel D₁ (f.1-e.1) e.2 f.2).re)) = _
  field_simp

end VacuumDensity
end Propagation
end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
