import FourthOdds

/-!
# The wider square at a four-thirds change of scale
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

lemma stretch_nn (p : 0 ≤ x) : 0 ≤ stretch x := by unfold stretch;positivity

lemma mono (p : 0 ≤ x) (e : x ≤ y) : stretch x ≤ stretch y := by
  unfold stretch
  linarith only [pow_le_pow_left₀ p e 2,e]

lemma wide (h : Trace F) (p : 0 < t) (b : 0 < x) (c : 0 < y)
    (i : F t a e ≤ 4/3 * F t x y) (j : F (2*t) a e = F (8*t/3) x y) :
    loss F t a e ≤ stretch (loss F t x y) := by
  have z := expand (h.lists b c).choose_spec p
  rw [loss,miss,j,sub_le_comm,exp_sub,le_div_iff₀ (exp_pos _)]
  rcases le_or_gt 0 (1-stretch (loss F t x y)) with u|u
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [i] :
      2 * F t a e ≤ 8*F t x y/3)) u).trans z
  exact (mul_nonpos_of_nonpos_of_nonneg u.le (exp_pos _).le).trans (exp_pos _).le

lemma first (h : Trace F) (p : 0 < t) :
    loss F t (2*t) (8*t/3) ≤ stretch (defect F t) := by
  have q : 0 < 2*t := by positivity
  have d : 0 < 8*t/3 := by positivity
  refine wide h p q q ?_ (h.turn q q d)
  have b := press_line (h.lists p q).choose_spec q (by linarith : 2*t ≤ 8*t/3)
  rw [h.turn p q d,h.turn p q q]
  apply le_of_mul_le_mul_right _ p
  linarith only [b]

lemma second (h : Trace F) (p : 0 < t) :
    loss F t (8*t/3) (8*t/3) ≤ stretch (loss F t (2*t) (8*t/3)) := by
  have q : 0 < 2*t := by positivity
  have d : 0 < 8*t/3 := by positivity
  refine wide h p q d ?_ (h.turn q d d)
  have b := press_line (h.lists d p).choose_spec q (by linarith : 2*t ≤ 8*t/3)
  rw [h.turn d d p,h.turn q d p] at b
  apply le_of_mul_le_mul_right _ p
  linarith only [b]

theorem both (h : Trace F) (p : 0 < t) (e : defect F t ≤ x) :
    loss F t (8*t/3) (8*t/3) ≤ stretch (stretch x) :=
  (second h p).trans (mono (nonneg h p (by positivity) (by positivity))
    ((first h p).trans (mono (nonneg h p (by positivity) (by positivity)) e)))

#print axioms stretch_nn
#print axioms mono
#print axioms wide
#print axioms first
#print axioms second
#print axioms both

end YMCS.Five.Exterior.Slab.Fourth
