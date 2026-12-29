import RectangleShift
/-!
# Two separate spatial axis exchanges and one thermal tilt
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}
def Meets (F : Box) (t x y a v : ℝ) :=
  powerPair a v ≤ moment (fun r => F r x y) t a

def Wins (F : Box) (t a v : ℝ) := Meets F t (t*a) (t*a) a v

lemma side (h : Trace F) (p : 0 < t) (e : 1 < a) (j : 1 ≤ s) (b : 0 < x) (c : 0 < y)
    (m : Valid v) (i : F t q r ≤ F t x y * s) (k : F (t*a) q r = F (t*(a*s)) x y)
    (d : Meets F t x y a v) (g : powerPair a u ≤ powerPair (a*s) v) :
    Meets F t q r a u := by
  have o := one_pos.trans e
  have z := dilate (h.lists b c).choose_spec p m e (le_mul_of_one_le_right o.le j) d
  refine (g.trans z).trans (exp_le_exp.mpr ?_)
  dsimp only
  rw [k]
  exact sub_le_sub_left ((mul_le_mul_of_nonneg_right i o.le).trans_eq (by ring)) _

theorem widen (h : Trace F) (p : 0 < t) (e : 1 < a) (j : 1 ≤ s) (m : Valid v)
    (l : Valid u) (d : Wins F t a v) (g : powerPair a u ≤ powerPair (a*s) v)
    (f : powerPair a w ≤ powerPair (a*s) u) :
    Meets F t (t*(a*s)) (t*(a*s)) a w := by
  have o := one_pos.trans e
  have b := mul_pos p o
  have r : t*a ≤ t*(a*s) := by rw [← mul_assoc]; exact le_mul_of_one_le_right b.le j
  have c := b.trans_le r
  have first : Meets F t (t*a) (t*(a*s)) a u := by
    refine side h p e j b b m ?_ (h.turn b b c) d g
    rw [h.turn p b c,h.turn p b b]
    apply le_of_mul_le_mul_right _ b
    exact (press_line (h.lists p b).choose_spec b r).trans_eq (by ring)
  refine side h p e j b c l ?_ (h.turn b c c) first f
  have q := press_line (h.lists c p).choose_spec b r
  rw [h.turn c c p,h.turn b c p] at q
  apply le_of_mul_le_mul_right _ b
  exact q.trans_eq (by ring)

theorem stride (h : Trace F) (p : 0 < t) (e : 1 < a) (j : 1 < s) (y : s ≤ a)
    (m : Valid v) (l : Valid u) (i : Valid w) (d : Wins F t a v)
    (g : powerPair a u ≤ powerPair (a*s) v) (f : powerPair a w ≤ powerPair (a*s) u)
    (z : Valid x) (r : w^s ≤ x) : Wins F (t*s) a x := by
  have o := one_pos.trans e
  have q := mul_pos p (mul_pos o (one_pos.trans j))
  unfold Wins Meets
  rw [show t*s*a = t*(a*s) by ring]
  exact (power_antitone z (i.power (one_pos.trans j)).1 r e).trans
    (cool (h.lists q q).choose_spec p i j y e (le_mul_of_one_le_left o.le j.le)
      (widen h p e j.le m l d g f))

#print axioms side
#print axioms widen
#print axioms stride
end YMCS.Marked.FiniteLevel.Rectangle
