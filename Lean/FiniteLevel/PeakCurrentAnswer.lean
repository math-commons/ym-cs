import PeakCurrentPoint
/-!
# The same current estimate supplies the pointwise one-link test
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}

def responseCost (K J m : ℝ) := 4*(1+2*K) + 2*J*m^4

theorem CurrentEstimate.response (law : CurrentEstimate paths A₀ R J)
    (p₀ : Chart U (m*h)) (cap : Cap U h) (o : Site M) (L : ℝ) (hh : 0 < h) (hs : h ≤ 1)
    (hm : 1 ≤ m) (sm : m*h ≤ R) (hk : 0 ≤ K) (p : Matched P paths K) :
    Response o h L (responseCost K J m) U (liftKernel paths U (dual U h)) A₀ := by
  intro x _ i u hu
  have hp := zero_lt_one.trans_le hm
  have low : 2*h^4 ≤ 2*(m*h)^4 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le
      (le_mul_of_one_le_left hh.le hm) 4) (by norm_num)
  have e : Moved U (singleLink U x i (h^4) u) (2*h^4) := by
    have z := singleLink_close U x i hu (a:=h^4)
      (by rw [abs_of_nonneg (by positivity : 0 ≤ h^4)]; exact pow_le_one₀ hh.le hs)
    rw [abs_of_nonneg (by positivity : 0 ≤ h^4)] at z
    exact z
  have y := law _ (by positivity) sm U p₀ _ _ _ (by positivity) low e (single_agrees U x i (h^4) u)
  rw [card_singleton,Nat.cast_one,mul_one,work_single] at y
  have z := test_error hu (p.current_point cap hh hs i x) (by positivity : 0 ≤ h^4)
  rw [fieldResponse,current_raw _ U hh] at y z
  simp only [real_inner_smul_left] at y z
  have a : (h^4)^3 ≤ h^8 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hh.le hs (by decide)
  unfold responseCost
  linarith only [y,z,mul_le_mul_of_nonneg_left a (show 0 ≤ 4*(1+2*K) by positivity)]

#print axioms CurrentEstimate.response

end YMCS.Peak.Lattice
