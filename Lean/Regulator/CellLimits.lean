import CellWeight
import StripBare
set_option autoImplicit false
open MeasureTheory Filter Finset Matrix Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest.Coupling
open Comparison
noncomputable section
variable {M N D H : Shape} {B : ℝ} {k : ℤ} {m n : ℕ}

def raw (B : ℝ) (k : ℤ) (n : ℕ) (f : Test M) :=
  ∫ U, regulated B n k U * f.w U ∂prior M

def partition (B : ℝ) (k : ℤ) (n : ℕ) (M : Shape) :=
  raw B k n (Test.sure M)

lemma raw_nonneg (p : 0 ≤ B) (k : ℤ) (n : ℕ) (f : Test M) : 0 ≤ raw B k n f :=
  integral_nonneg fun U => mul_nonneg (regulated_nonneg p n k U) (f.lo U)

lemma raw_mono (p : 0 ≤ B) (k : ℤ) (n : ℕ) {f g : Test M}
    (h : ∀ U, f.w U ≤ g.w U) : raw B k n f ≤ raw B k n g := by
  have a : Integrable (regulated B n k) (prior M) := (regulated_cont (M := M) B n k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  exact integral_mono (f.weight a) (g.weight a)
    (fun U => mul_le_mul_of_nonneg_left (h U) (regulated_nonneg p _ _ _))

lemma raw_limit (p : 0 ≤ B) (k : ℤ) (f : Test M) :
    Tendsto (fun n => raw B k n f) atTop (𝓝 (f.doubled (Laws.start M B k))) := by
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Field M => ‖determinant k U‖^2)
  · exact fun i => (regulated_cont _ _ _).aestronglyMeasurable.mul f.meas.aestronglyMeasurable
  · exact ((determinant_continuous k).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro i
    filter_upwards with U
    rw [Real.norm_of_nonneg (mul_nonneg (regulated_nonneg p _ _ _) (f.lo U))]
    exact (mul_le_of_le_one_right (regulated_nonneg p _ _ _) (f.hi U)).trans
      (mul_le_of_le_one_left (sq_nonneg _) (polynomial_bound p i U))
  · filter_upwards with U
    exact ((polynomial_limit B U).mul_const _).mul_const _

lemma partition_limit (p : 0 ≤ B) (k : ℤ) (M : Shape) :
    Tendsto (fun n => partition B k n M) atTop (𝓝 (Laws.start M B k).zP) := by
  simpa [Test.doubled,Test.sure,Laws.zP,partition] using raw_limit p k (Test.sure M)

lemma empty_law (B : ℝ) (k : ℤ) (f : Test M) :
    f.doubled (Laws.start M B 0) = f.pure (Laws.start M B k) ∧
    (Laws.start M B 0).zP = (Laws.start M B k).zE := by
  simp [Test.doubled,Test.pure,Laws.zP,Laws.zE,Laws.start,paired,determinant]

end
end YMCS.Torus.Vacuum.Forest.Coupling
