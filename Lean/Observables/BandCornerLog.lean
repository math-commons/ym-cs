import BandCorners

/-!
# Comparing one, two and four times the base length
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}

def anchor (F : Box) (d : ℕ) (t : ℝ) := F t t t - log d

lemma cost_abs (p : 0 < d) (g : |cost F d t x y| ≤ e) :
    |2*F t x y - F (2*t) x y - log d| ≤ e := by
  rw [cost,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)] at g
  exact (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast p : (1:ℝ) ≤ d)).trans g

lemma cost_low (p : 0 < d) (g : -e ≤ cost F d t x y) (w : 0 ≤ e) :
    F (2*t) x y ≤ 2*F t x y - log d + e := by
  have j : (1:ℝ) ≤ d := by exact_mod_cast p
  unfold cost at g
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
  linarith only [g,mul_le_mul_of_nonneg_left j w]

lemma Edges.anchor_fit (a : Trace F) (p : 0 < d) (h : 0 < t) (u : Edges F d t e) :
    |F t t (2*t) - (log d + 2*anchor F d t)| ≤ e ∧
    |F t (2*t) (2*t) - (log d + 4*anchor F d t)| ≤ 3*e ∧
    |F (2*t) (2*t) (2*t) - (log d + 8*anchor F d t)| ≤ 7*e := by
  have i : 0 < 2*t := by positivity
  have b := cost_abs p u.a
  have c := cost_abs p u.b
  rw [a.turn i h h,a.turn h i h] at b
  rw [← a.turn h i i] at c
  obtain ⟨j,k⟩ := abs_le.mp b
  obtain ⟨l,m⟩ := abs_le.mp c
  obtain ⟨r,s⟩ := abs_le.mp (cost_abs p u.c)
  unfold anchor
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [j,k,l,m,r,s]

lemma outer_logs (a : Trace F) (p : 0 < d) (h : 0 < t)
    (u : Edges F d t e) (v : Edges F d (2*t) e) (r : Guards F d t b) (l : b ≤ e) :
    F t t (4*t) ≤ log d + 4*anchor F d t + 3*e ∧
    F t (4*t) (4*t) ≤ log d + 16*anchor F d t + 15*e ∧
    F (4*t) (4*t) (4*t) ≤ log d + 64*anchor F d t + 63*e := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  have f := (abs_nonneg _).trans u.a
  have g := cost_low p ((neg_le_neg l).trans r.square) f
  have w := cost_low p ((neg_le_neg l).trans r.first) f
  have y := cost_low p ((neg_le_neg l).trans r.second) f
  rw [a.turn j h h,a.turn h j h,a.turn i h h,a.turn h i h] at g
  rw [← a.turn h i j,← a.turn h i i] at w
  rw [a.turn j j h,a.turn i j h] at y
  obtain ⟨c,m,n⟩ := u.anchor_fit a p h
  have z := (v.anchor_fit a p i).2.2
  rw [anchor] at z
  rw [show 4*t=2*(2*t) by ring]
  refine ⟨?_,?_,?_⟩ <;> linarith only [g,w,y,(abs_le.mp c).2,(abs_le.mp m).2,
    (abs_le.mp n).2,(abs_le.mp z).2]

#print axioms cost_abs
#print axioms cost_low
#print axioms Edges.anchor_fit
#print axioms outer_logs

end YMCS.Five.Exterior.Slab.Band
