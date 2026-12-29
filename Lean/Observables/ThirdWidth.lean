import ThirdOdds

/-!
# Widen both spatial sides by three halves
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

lemma first (h : Trace F) (p : 0 < t) :
    loss F t (2*t) (3*t) ≤ 3/2*defect F t := by
  have q : 0 < 2*t := by positivity
  have d : 0 < 3*t := by positivity
  refine wide h p q q ?_ (h.turn q q d)
  have b := press_line (h.lists p q).choose_spec q (by linarith : 2*t ≤ 3*t)
  rw [h.turn p q d,h.turn p q q]
  apply le_of_mul_le_mul_right _ p
  linarith only [b]

lemma second (h : Trace F) (p : 0 < t) :
    loss F t (3*t) (3*t) ≤ 3/2*loss F t (2*t) (3*t) := by
  have q : 0 < 2*t := by positivity
  have d : 0 < 3*t := by positivity
  refine wide h p q d ?_ (h.turn q d d)
  have b := press_line (h.lists d p).choose_spec q (by linarith : 2*t ≤ 3*t)
  rw [h.turn d d p,h.turn q d p] at b
  apply le_of_mul_le_mul_right _ p
  linarith only [b]

theorem both (h : Trace F) (p : 0 < t) :
    loss F t (3*t) (3*t) ≤ 9/4*defect F t := by
  linarith only [first h p,second h p]

theorem square_odds (h : Trace F) (p : 0 < t) (e : defect F t ≤ x)
    (b : 27/8*x < 1) :
    2*(defect F (3*t/2)*(1-27/8*x))^2 ≤
      (1-defect F (3*t/2))^2*(9/4*x)^3 := by
  have q : 0 < 3*t := by positivity
  have a := nonneg h p q q
  have i := both h p
  have j : loss F t (3*t) (3*t) ≤ 9/4*x := by linarith only [i,e]
  have c := nonneg h (show 0 < 3*t/2 by positivity) q q
  rw [defect,show 2*(3*t/2) = 3*t by ring]
  have t₀ : 0 ≤ 1-3/2*loss F t (3*t) (3*t) := by linarith only [j,b]
  have u := odds (h.lists q q).choose_spec p t₀
  refine le_trans ?_ (u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a j 3) (sq_nonneg _)))
  unfold loss at j
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg c (by linarith only [b]))
    (mul_le_mul_of_nonneg_left (by linarith only [j]) c) 2) (by norm_num)

#print axioms first
#print axioms second
#print axioms both
#print axioms square_odds

end YMCS.Five.Exterior.Slab.Third
