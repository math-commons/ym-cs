import TiltProfile
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open Vertices Gibbs MeasureTheory
variable {ι J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {V : Input ι α E ℂ} {P : Parameters} {v : α → ℂ}
  {N b : ℝ} {A : Conditioning.Cover ι J N} {z w : ℂ}
variable [Fintype ι] [LinearOrder ι]
open Finset

def rotation (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ofRealCLM.comp reCLM + z • ofRealCLM.comp imCLM

omit [Fintype ι] [LinearOrder ι] in
lemma spin_coeff (a : α) : spin V v z a * (6 * V.coeff a) = rotation z (v a * V.coeff a) := by
  by_cases e : V.coeff a = 0
  · simp [e]
  exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) e)

omit [Fintype ι] [LinearOrder ι] in
lemma rotated_term (r : Room P) (x : ι → E) (a : α) :
    oneTerm (amplified V) r.more (spin V v z) x a = rotation z (oneTerm V P v x a) := by
  rw [oneTerm,oneTerm,Input.term,Input.term,mul_smul_comm,mul_smul_comm,map_smul]
  exact congrArg (fun y : ℂ => (P.t ^ V.p a * ∏ j, V.coord a j (Input.clip P (x (V.loc a j)))) • y) (spin_coeff a)

lemma full_rotation (r : Room P) (t : Local V P v A b) (z : ℂ) (x : ι → E) :
    PatchLaw.exponent (amplified V) r.more univ (spin V v z) x =
      rotate z (PatchLaw.exponent V P univ v x) := by
  have h : rotate z = rotation z := rfl
  rw [h]
  simp only [PatchLaw.exponent,Finset.subset_univ,if_true]
  exact (tsum_congr (rotated_term r x)).trans ((rotation z).map_tsum (t.terms x)).symm

end TiltDisk
end YMCS.SignedCover
end
