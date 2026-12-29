import PhysicalFiber
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]


lemma positive_kernel (s : ℝ) (U : Field (fine l M)) (V : Field M) :
    0 < kernel l M s U V := div_pos (prod_pos fun _ _ => Real.exp_pos _)
      (pow_pos (normal_pos s) _)

theorem normalized_kernel (s : ℝ) (U : Field (fine l M)) (V : Field M) :
    kernel l M s U V =
    Real.exp (-(s * distance l M U V)) / normal s ^ Fintype.card (Site M × Axis) := by
  unfold kernel std Slice.factor distance
  rw [← Real.exp_sum,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.mul_sum,Finset.sum_neg_distrib,lag,Pi.mul_apply,Pi.inv_apply]

def heat (τ t : ℝ) := (τ*t^2)⁻¹

lemma center_ratio (U Z : Field (fine l M)) (V : Field M) (τ t : ℝ) :
    kernel l M (heat τ t) Z V =
    kernel l M (heat τ t) U V *
      Real.exp ((distance l M U V - distance l M Z V) / (τ*t^2)) := by
  rw [normalized_kernel,normalized_kernel,div_mul_eq_mul_div,← Real.exp_add]
  unfold heat
  congr 2
  rw [div_eq_mul_inv]
  ring

def common (ν : Measure Colour.Triple)
    (W : Form (Slice.bare l M τ A V U)) (t r : ℝ) :=
  stationaryFactor ν W t r * kernel l M (heat τ t) U V

lemma common_pos (p : 0 < t) (d : 0 < r) : 0 < common ν W t r :=
  mul_pos (stationary_pos W ν p d) (positive_kernel _ _ _)

def relative (ν : Measure Colour.Triple)
    (W : Form (Slice.bare l M τ A V U)) (t r : ℝ) (F : Field (fine l M) → ℂ) :=
  ∫ X, varying W F t X ∂Conditioned.product ν r

variable {D : Window l M}

/-- Kernel normalization, all Haar constants, inverse Hessian
determinant and Gaussian mass are separated only once. -/
theorem Identifies.absolute (j : Identifies D W t r) (p : 0 < t) (d : 0 < r)
    {F : Field (fine l M) → ℂ} (h : Admitted F) (u : F U ≠ 0) :
    D.cut.applyK (heat τ t) F V =
      (common ν W t r : ℂ) * F U * relative ν W t r F := by
  rw [j.integral ν p d h,relative,← integral_const_mul,← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  dsimp only
  rw [center_ratio U (displaced W t X) V τ t]
  simp only [common,varying,displaced,Complex.real_smul,Complex.ofReal_mul]
  field_simp

theorem Identifies.positive_channel (j : Identifies D W t r) (p : 0 < t) (d : 0 < r)
    {F : Field (fine l M) → ℝ} (h : Admitted (fun Z => (F Z:ℂ))) (u : F U ≠ 0) :
    ((D.cut.applyK (heat τ t) F V:ℝ):ℂ) =
      (common ν W t r : ℂ) * F U * relative ν W t r (fun Z => (F Z:ℂ)) := by
  rw [congrFun (D.cast (heat τ t) F) V]
  exact j.absolute W ν p d h (Complex.ofReal_ne_zero.mpr u)

end
end YMCS.Torus.Vacuum.Comparison
