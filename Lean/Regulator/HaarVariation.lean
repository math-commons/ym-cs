import RejectIdentity
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Laws

def mass (Y : Laws M) := ∫ U, ‖Y.a U‖ ∂prior M

lemma le_mass (Y : Laws M) : ‖Y.trace‖ ≤ Y.mass :=
  norm_integral_le_integral_norm _

lemma diff_trace (X Y : Laws M) : ‖X.trace - Y.trace‖ ≤ (X.sub Y).mass := by
  rw [trace,trace,← integral_sub X.ia Y.ia]
  exact (X.sub Y).le_mass

lemma sure_mass (Y : Laws M) : (Test.sure M).variation Y = Y.mass := by
  simp [Test.variation, Test.sure,mass]

lemma contract (c : Cut l M) (hs : 0 ≤ s) (Y : Laws (fine l M)) :
    (Y.out c hs).mass ≤ (Test.back c hs (Test.sure M)).variation Y := by
  have e := Test.adjoint c (Test.sure M) hs Y.ia.norm
  simp only [Test.sure,one_mul,smul_eq_mul] at e
  refine (integral_mono (Y.out c hs).ia.norm (c.int_apply hs Y.ia.norm) ?_).trans_eq ?_
  · intro V
    simp only [out,Cut.applyK]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    exact Eventually.of_forall fun U => by
      simp only [norm_smul,Real.norm_of_nonneg (c.nn _ _ _),smul_eq_mul]
  · rw [e]
    simp only [Test.variation,Test.sure,mul_comm]

theorem full (hs : 0 ≤ s) (Y : Laws (fine l M)) :
    (Y.out (Cut.whole l M) hs).mass ≤ Y.mass := by
  refine (contract _ hs Y).trans ?_
  rw [← sure_mass]
  apply integral_mono ((Test.back _ hs _).weight Y.ia.norm) ((Test.sure _).weight Y.ia.norm)
  exact fun U => mul_le_mul_of_nonneg_left ((Test.back _ hs _).hi U) (norm_nonneg _)

end Laws

end
end YMCS.Torus.Vacuum.Comparison
