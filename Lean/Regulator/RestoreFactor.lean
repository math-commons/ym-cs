import QuantumChange

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)} {V : Field M}
    {τ : ℝ} (W : Form (bare l M τ energy V U))

variable {z : ℝ} (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1)


def sourceX (R t : ℝ) (u : Slot l M → ℝ) := (R/t) • wave u

lemma source_move (R : ℝ) {t : ℝ} (p : 0 < t) :
    offset W t (sourceX R t u) = offset W R (wave u) := by
  rw [sourceX,offset_scale,offset,offset,smul_smul,div_mul_cancel₀ _ p.ne']

lemma source_restore (R t : ℝ) :
    restoreGaussian (sourceX R t u) = Real.exp ((R/t)^2 * length2 u / 2) := by
  rw [restoreGaussian,sourceX,show (WithLp.toLp 2 ((R/t) • wave u) : Space2 l M) =
    (R/t) • WithLp.toLp 2 (wave u) from rfl,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

def OutputUnits (β : ℝ) (l : ℕ+) (t : ℝ) := β * t^2 = (l.val:ℝ)

lemma matching {β R t : ℝ} (p : 0 < t) (b : OutputUnits β l t) (Z : Field (fine l M)) :
    Real.exp (-(t^2)⁻¹ * (cost0 τ V Z - cost0 τ V U - R^2 * length2 u / 2)) =
      gauge β Z / gauge β U *
      Real.exp ((distance l M U V - distance l M Z V) / (τ * t^2)) *
      restoreGaussian (sourceX R t u) := by
  rw [source_restore,gauge,gauge,← Real.exp_sub,← Real.exp_add,← Real.exp_add,cost0,cost0]
  unfold OutputUnits at b
  rw [← b]
  congr 1
  rw [div_eq_mul_inv _ (τ * t^2),_root_.mul_inv_rev]
  have : (t^2:ℝ) ≠ 0 := by positivity
  field_simp
  ring

include h in
theorem classical_factor {L : Origin l M → HighSeries l M}
    (a : Expansion s W τ z V U L) {β t : ℝ} (p : 0 < t) (b : OutputUnits β l t) :
    Complex.exp (Complex.ofReal (-(t^2)⁻¹) * ∑ i, evaluate (unitPoint u h) (fromDegree 3 (L i))) =
      Complex.ofReal (gauge β (shifted W U (s.σ*z) u) / gauge β U *
      Real.exp ((distance l M U V - distance l M (shifted W U (s.σ*z) u) V) / (τ * t^2)) *
      restoreGaussian (sourceX (s.σ*z) t u)) := by
  rw [cubic_value s W a u h,← Complex.ofReal_mul,← Complex.ofReal_exp,matching u p b]


end
end YMCS.Torus.Vacuum.Slice
