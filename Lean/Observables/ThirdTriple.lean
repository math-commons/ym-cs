import ThirdPower

/-!
# The third moment controls transverse widening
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

lemma third_id (W : ℕ → ℝ) :
    6*u W 3 = moments W 1 ^ 3 - 3*moments W 1 * moments W 2 + 2*moments W 3 := by
  norm_num [u,coefficient,newton]
  ring

lemma triple (a : HeatList f X) (p : 0 < t) :
    exp (f t)^3 * (1 - 3/2*miss f t) ≤ exp (f (3*t)) := by
  have h := u_nn (thermal_list a p) 3
  have q := third_id (thermal X t)
  rw [moments_eq a p (by decide : 0<1),moments_eq a p (by decide : 0<2),
    moments_eq a p (by decide : 0<3)] at q
  push_cast at q
  rw [one_mul,pow_one,miss_id] at q
  have i := rpow_pos_of_pos a.top t
  field_simp at q
  linarith only [q,mul_nonneg h (pow_nonneg i.le 3)]

theorem expand (h : Trace F) (p : 0 < t) (b : 0 < x) (c : 0 < y) :
    1 - exp (F (3*t) x y - 3*F t x y) ≤ 3/2 * loss F t x y := by
  rw [exp_sub,show exp (3*F t x y) = exp (F t x y)^3 from by
    simpa using exp_nat_mul (F t x y) 3]
  rw [sub_le_comm,le_div_iff₀ (by positivity),mul_comm]
  exact triple (h.lists b c).choose_spec p

lemma wide (h : Trace F) (p : 0 < t) (b : 0 < x) (c : 0 < y)
    (i : F t a e ≤ 3/2 * F t x y) (j : F (2*t) a e = F (3*t) x y) :
    loss F t a e ≤ 3/2 * loss F t x y := by
  refine le_trans ?_ (expand h p b c)
  rw [loss,miss,j]
  exact sub_le_sub_left (exp_le_exp.mpr (by linarith only [i])) _

#print axioms third_id
#print axioms triple
#print axioms expand
#print axioms wide

end YMCS.Five.Exterior.Slab.Third
