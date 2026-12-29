import ExteriorHeat
/-! A crossed-time estimate using cyclic symmetry only. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

def loss (F : Box) (t x y : ℝ) := miss (fun s => F s x y) t

lemma nonneg (w : Trace F) (a : 0 < t) (b : 0 < x) (c : 0 < y) :
    0 ≤ loss F t x y := by
  obtain ⟨_,h⟩ := w.lists b c
  exact miss_nn h a

lemma cooling (w : Trace F) (a : 0 < t) (b : 0 < x) (c : 0 < y)
    (g : loss F t x y ≤ 1/2) : loss F (2*t) x y ≤ 4*(loss F t x y)^2 := by
  obtain ⟨_,h⟩ := w.lists b c
  exact cooled h a g

lemma cross_real {u v z : ℝ} (hu : exp u ≤ 1) (hv : exp v ≤ 1) (hz : 2*u+v ≤ z) :
    1 - exp z ≤ 2*(1-exp u)+(1-exp v) := by
  have q := exp_le_exp.mpr hz
  rw [exp_add,two_mul,exp_add] at q
  nlinarith only [q,sq_nonneg (1 - exp u),
    mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (mul_le_one₀ hu (exp_pos _).le hu))]

lemma cool_log (w : Trace F) (a : 0 < t) (b : 0 < x) (c : 0 < y) :
    exp (F (2*t) x y - 2*F t x y) ≤ 1 :=
  sub_nonneg.mp (nonneg w a b c)

theorem extend_x (w : Trace F) (a : 0 < t) (b : 0 < x) (c : 0 < y) :
    loss F t (2*x) y ≤ 2*loss F t x y + loss F x y (2*t) := by
  have d : 0 < 2*t := by positivity
  have e : 0 < 2*x := by positivity
  apply cross_real (cool_log w a b c) (cool_log w b c d)
  have eq : ∀ {l m n}, 0 < l → 0 < m → 0 < n → F m n l = F l m n :=
    fun {l m n} hl hm hn => w.turn hm hn hl
  have z := exp_le_one_iff.mp (cool_log w b c a)
  rw [eq a e c,eq a b c] at z
  rw [eq d e c,eq d b c]
  linarith

theorem extend_y (w : Trace F) (a : 0 < t) (b : 0 < x) (c : 0 < y) :
    loss F t x (2*y) ≤ 2*loss F t x y + loss F y (2*t) x := by
  have d : 0 < 2*t := by positivity
  have e : 0 < 2*y := by positivity
  apply cross_real (cool_log w a b c) (cool_log w c d b)
  have z := exp_le_one_iff.mp (cool_log w c a b)
  rw [← w.turn a b e,← w.turn a b c] at z
  rw [← w.turn d b e,← w.turn d b c]
  linarith

end Exterior
end YMCS.Five
end
