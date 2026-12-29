import FourthWidth

/-!
# Combining the three moment bounds at one scale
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

structure Step (x y : ℝ) : Prop where
  valid : ∃ a b c : ℝ, stretch x ≤ a ∧ stretch a ≤ b ∧ stretch b ≤ c ∧
    c < 1 ∧ 0 < y ∧ (1-y)^3*b^4 ≤ 2*(y*(1-c))^3

theorem Step.bound (h : Trace F) (p : 0 < t) (d : defect F t ≤ x) (r : Step x y) :
    defect F (4*t/3) ≤ y := by
  obtain ⟨a,b,c,i,j,k,e,u,w⟩ := r.valid
  have q : 0 < 8*t/3 := by positivity
  have v := nonneg h p q q
  have m := nonneg h (show 0 < 4*t/3 by positivity) q q
  have z := (both h p d).trans ((mono (stretch_nn
    ((nonneg h p (by positivity : 0 < 2*t) (by positivity : 0 < 2*t)).trans d)) i).trans j)
  have o := (mono v z).trans k
  have g : 0 < 1-c := sub_pos.mpr e
  have b₀ : 1-c ≤ 1-stretch (loss F t (8*t/3) (8*t/3)) := sub_le_sub_left o _
  have f := odds (h.lists q q).choose_spec p (g.le.trans b₀) m
  rw [defect,show 2*(4*t/3) = 8*t/3 by ring]
  let V := loss F (4*t/3) (8*t/3) (8*t/3)
  have h₀ : 0 ≤ 1-V := by unfold V; rw [loss,miss,sub_sub_cancel];positivity
  have t₀ : 2*(V*(1-c))^3 ≤ (1-V)^3*b^4 := by
    refine le_trans ?_ (f.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v z 4) (pow_nonneg h₀ 3)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg m g.le)
      (mul_le_mul_of_nonneg_left b₀ m) 3) (by norm_num)
  by_contra! l
  have s : y < V := l
  have y₀ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h₀ (sub_le_sub_left s.le 1) 3) (show 0 ≤ b^4 by positivity)
  have t₁ := pow_lt_pow_left₀ (mul_lt_mul_of_pos_right s g) (mul_nonneg u.le g.le)
    (by decide : (3:ℕ) ≠ 0)
  exact (mul_lt_mul_of_pos_left t₁ two_pos).not_ge (t₀.trans (y₀.trans w))

#print axioms Step.bound

end YMCS.Five.Exterior.Slab.Fourth
