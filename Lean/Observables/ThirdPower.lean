import SquarePhysical

/-!
# Cooling exterior coefficients by the factor three halves
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Third
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

lemma add_cube (p : 0 ≤ a) (q : 0 ≤ b) (i : u₀^2 ≤ a^3) (j : v₀^2 ≤ b^3) :
    (u₀+v₀)^2 ≤ (a+b)^3 := by
  have h : u₀*v₀ ≤ a*b*(a+b) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have t := mul_le_mul i j (sq_nonneg _) (by positivity)
    nlinarith only [t,mul_nonneg (sq_nonneg (a*b)) (sq_nonneg (a-b)),
      show 0 ≤ (a*b)^3 by positivity]
  linarith only [i,j,h,show 0 ≤ a*b*(a+b) by positivity]

lemma finite_cube {w v : ℕ → ℝ} (h : ∀ i, 0 ≤ w i) (q : ∀ i, v i ^ 2 = w i ^ 3)
    (s : Finset ℕ) (p : ℕ) : elem v p s ^ 2 ≤ elem w p s ^ 3 := by
  induction s using Finset.induction_on generalizing p with
  | empty => cases p <;> simp [elem]
  | @insert i s hi ih =>
    cases p with
    | zero => simp [elem]
    | succ p =>
      rw [elem_insert _ _ hi,elem_insert _ _ hi]
      refine add_cube (elem_nn h _ _) (mul_nonneg (h _) (elem_nn h _ _)) (ih _) ?_
      rw [mul_pow,mul_pow,q]
      exact mul_le_mul_of_nonneg_left (ih p) (pow_nonneg (h _) _)

theorem cooling (h : HeatList f X) (p : 0 < t) (n : ℕ) :
    u (thermal X (3*t/2)) n ^ 2 ≤ u (thermal X t) n ^ 3 := by
  have e (i : ℕ) : thermal X (3*t/2) i ^ 2 = thermal X t i ^ 3 := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,thermal_power h,thermal_power h]
    push_cast
    ring_nf
  exact le_of_tendsto_of_tendsto' ((u_limit (thermal_list h (by positivity : 0 < 3*t/2)) n).pow 2)
    ((u_limit (thermal_list h p) n).pow 3)
    (fun j => finite_cube (thermal_list h p).nn e (range j) n)

#print axioms add_cube
#print axioms finite_cube
#print axioms cooling

end YMCS.Five.Exterior.Slab.Third
