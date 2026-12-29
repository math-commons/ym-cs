import PeakClearCross
import PeakClearDifference
/-!
# Splitting a symmetric form at the averaged shell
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

def surfaceCost (K c : ℝ) := 24*51^3*K*c^2

lemma surfaceCost_pos (hk : 0 ≤ K) (c : ℝ) : 0 ≤ surfaceCost K c := by
  unfold surfaceCost
  positivity

theorem Separated.split (p : Separated o h R F D E) (f : Coefficients P h K)
    (sy : SymmetricForm P h) (hh : 0 < h) (sm : h ≤ 1)
    (hr : 0 ≤ R) (hk : 0 ≤ K) (hc : 0 ≤ c)
    (fit : R+8 ≤ 17*s) (sz : h^3*(shell o h R).card ≤ 51^3*s^2)
    (low : h*s ≤ 1) (f₀ : ∀ j, ‖F j‖ ≤ c) (d₀ : ∀ j, ‖D j‖ ≤ c) (e : ∀ j, ‖E j‖ ≤ c) :
    quadratic P h D + quadratic P h E - quadratic P h F ≤ surfaceCost K c*s^2 := by
  have u (i : Axis) : ‖(D+E) i‖ ≤ 2*c := by
    rw [Pi.add_apply,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (d₀ i) (e i))
  have v (i : Axis) : ‖F i‖ ≤ 2*c := (f₀ i).trans (by linarith)
  have e₁ := (abs_le.mp (sy.compare f hh hk (by positivity) u v
    (p.difference hh f₀ d₀ e))).2
  have e₂ := (abs_le.mp (p.cross f hh sm hr hk hc d₀ e)).1
  have a₀ : h*volumeCost (R+3) ≤ 51^3*s^2 := by
    have r₀ := pow_le_pow_left₀ (by positivity : 0 ≤ 3*(R+3+1))
      (show 3*(R+3+1) ≤ 51*s by linarith) 3
    exact (mul_le_mul_of_nonneg_left r₀ hh.le).trans
      (by linarith only [mul_le_mul_of_nonneg_right low (sq_nonneg s)])
  have id := sy.shift D E
  rw [sy D E,← quadratic] at id
  unfold surfaceCost
  linarith only [id,e₁,e₂,mul_le_mul_of_nonneg_right sz
    (by positivity : 0 ≤ K*c^2),mul_le_mul_of_nonneg_right a₀ (by positivity : 0 ≤ K*c^2)]

#print axioms surfaceCost_pos
#print axioms Separated.split

end YMCS.Peak.Lattice
