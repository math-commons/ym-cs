import NearRoots
/-!
# A polynomial radius for perturbing the finite Wilson matrix in link coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Near
open Matrix LocalDet
open scoped Matrix.Norms.L2Operator

open BulkFree WilsonFree
variable {U : Field N} {u : ℝ}

def Close (u : ℝ) (U : Field N) := ∀ e, Vacuum.defect (U e) ≤ 2 * (u⁻¹)^2

lemma perturbation (a : Close u U) (p : 0 < u) (i j : State N) :
    ‖(dirac U - dirac (1:Field N)) i j‖ ≤ 48*u⁻¹ := by
  have e : Envelope U j (2*(u⁻¹)^2) :=
    ⟨by positivity, fun b x _ d => (a (x,d)).trans (le_mul_of_one_le_left
      (by positivity) (cost_ge j b))⟩
  have h := (entry_control e i j).each 0
  have b : rotated U 0 = U := by funext x; simp [rotated,pulse,palette,Torus.rotate]
  have f : cost j j = 1 := by simp [cost]
  rw [delta,b,f,one_mul] at h
  refine h.trans ?_
  rw [show 48*u⁻¹=24*(2*u⁻¹) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (u⁻¹)]⟩

lemma identity_cap (M : Shape) : Cap (1/30) (1:Field M) := by
  refine ⟨by norm_num,fun x i j => ?_⟩
  norm_num [face]

def rel (U : Field N) := (dirac (1:Field N))⁻¹ * dirac U

lemma relative_entry (a : Close u U) (p : 0 < u) (i j : State N) :
    ‖(rel U-1) i j‖ ≤ BulkFree.size N * (96*u⁻¹) := by
  have e : rel U - 1 = (dirac (1:Field N))⁻¹ * (dirac U - dirac (1:Field N)) := by
    rw [Matrix.mul_sub,Matrix.nonsing_inv_mul _ (cap_unit (identity_cap N)),rel]
  rw [e,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : State N, 96*u⁻¹ := sum_le_sum fun b _ => by
      have h := (SpectralRows.entryBound _ i b).trans (inverse_norm (identity_cap N))
      rw [norm_mul,show 96*u⁻¹=2*(48*u⁻¹) by ring]
      exact mul_le_mul (h.trans (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩))
        (perturbation a p b j) (norm_nonneg _) (by norm_num)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,BulkFree.size]

theorem relative_det (a : Close u U) (p : 0 < u) :
    ‖(rel U).det-1‖+1 ≤ exp (96 * (BulkFree.size N)^3 * u⁻¹) := by
  refine (det_error (relative_entry a p)).trans_eq ?_
  unfold BulkFree.size; congr 1; ring

end Near

end SiteCut

#print axioms SiteCut.Near.perturbation
#print axioms SiteCut.Near.identity_cap
#print axioms SiteCut.Near.relative_entry
#print axioms SiteCut.Near.relative_det

end FiveBox
end YMCS.Marked.FiniteLevel
