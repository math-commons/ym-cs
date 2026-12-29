import ThirdPhysical

/-!
# Cooling exterior coefficients by the factor four thirds
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Fourth
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

lemma add_four (p : 0 ≤ a) (q : 0 ≤ b) (i : u₀^3 ≤ a^4) (j : v₀^3 ≤ b^4) :
    (u₀+v₀)^3 ≤ (a+b)^4 := by
  let g := (a+b)^((↑(3:ℕ):ℝ)⁻¹)
  have e : g^3 = a+b := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have r {a b : ℝ} : a^3 ≤ b^3 ↔ a ≤ b := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow_le_pow (R:=ℝ)
  have s : u₀ ≤ a*g := by
    rw [← r,mul_pow,e]
    linarith only [i,mul_nonneg (pow_nonneg p 3) q]
  have t : v₀ ≤ b*g := by
    rw [← r,mul_pow,e]
    linarith only [j,mul_nonneg (pow_nonneg q 3) p]
  have x := add_le_add s t
  rw [← add_mul] at x
  exact (r.mpr x).trans_eq (by rw [mul_pow,e];ring)

lemma finite_four {w v : ℕ → ℝ} (h : ∀ i, 0 ≤ w i) (q : ∀ i, v i ^3 = w i ^4)
    (s : Finset ℕ) (p : ℕ) : elem v p s ^3 ≤ elem w p s ^4 := by
  induction s using Finset.induction_on generalizing p with
  | empty => cases p <;> simp [elem]
  | @insert i s hi ih =>
    cases p with
    | zero => simp [elem]
    | succ p =>
      rw [elem_insert _ _ hi,elem_insert _ _ hi]
      refine add_four (elem_nn h _ _) (mul_nonneg (h _) (elem_nn h _ _)) (ih _) ?_
      rw [mul_pow,mul_pow,q]
      exact mul_le_mul_of_nonneg_left (ih p) (pow_nonneg (h _) _)

theorem cooling (h : HeatList f X) (p : 0 < t) (n : ℕ) :
    u (thermal X (4*t/3)) n ^3 ≤ u (thermal X t) n ^4 := by
  have e (i : ℕ) : thermal X (4*t/3) i ^3 = thermal X t i ^4 := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,thermal_power h,thermal_power h]
    push_cast
    ring_nf
  exact le_of_tendsto_of_tendsto' ((u_limit (thermal_list h (by positivity : 0 < 4*t/3)) n).pow 3)
    ((u_limit (thermal_list h p) n).pow 4)
    (fun j => finite_four (thermal_list h p).nn e (range j) n)

#print axioms add_four
#print axioms finite_four
#print axioms cooling

end YMCS.Five.Exterior.Slab.Fourth
