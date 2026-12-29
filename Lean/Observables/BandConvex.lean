import BandCornerLog

/-!
# A convex comparison from the dyadic corners to the five-box measurements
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

lemma third_side (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y) :
    3*F (3*t) x y ≤ F t x y + 2*F (4*t) x y := by
  have m := (a.convex i j).2 (show t ∈ Set.Ioi 0 from h)
    (show 4*t ∈ Set.Ioi (0:ℝ) from (by positivity : 0 < 4*t))
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  simp only [smul_eq_mul] at m
  rw [show 1/3*t+2/3*(4*t)=3*t by ring] at m
  linarith only [m]

lemma cubic_third (a : Trace F) (h : 0 < t) :
    27*(F t t t + 3*F t t (3*t) + 3*F t (3*t) (3*t) + F (3*t) (3*t) (3*t)) ≤
    8*(8*F t t t + 12*F t t (4*t) + 6*F t (4*t) (4*t) + F (4*t) (4*t) (4*t)) := by
  have i : 0 < 3*t := by positivity
  have j : 0 < 4*t := by positivity
  have b := third_side a h h h
  have c := third_side a h h j
  have d := third_side a h j h
  have e := third_side a h j j
  have g := third_side a h i h
  have k := third_side a h i j
  have m := third_side a h i i
  linarith only [b,c,d,e,g,k,m,a.turn h h i,a.turn h h j,a.turn j h h,a.turn h j j,
    a.turn j j h,a.turn h i i,a.turn i h h,a.turn i h j,a.turn j i h,a.turn j j i,
    a.turn i j j,a.turn h i j,a.turn i j h,a.turn j i i,a.turn h j i,a.turn i i h,a.turn i i j]

lemma log_middle (a : Trace F) (h : 0 < t) (p : 0 < d) (u : Edges F d t e)
    (v : F t t (4*t) ≤ log d + 4*anchor F d t + 3*e) :
    |(3*F t t t - F t t (3*t))/2 - log d| ≤ e := by
  have b := third_side a h h h
  have i : 0 < 3*t := by positivity
  have j : 0 < 4*t := by positivity
  have k : 0 < 2*t := by positivity
  have m := (a.convex h h).2 (show t ∈ Set.Ioi 0 from h)
    (show 3*t ∈ Set.Ioi (0:ℝ) from i)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at m
  rw [show 1/2*t+1/2*(3*t)=2*t by ring] at m
  have z := (u.anchor_fit a p h).1
  unfold anchor at z v
  rw [abs_le]
  constructor <;> linarith only [b,v,m,(abs_le.mp z).1,a.turn h h i,a.turn h h j,a.turn h h k]

#print axioms third_side
#print axioms cubic_third
#print axioms log_middle

end YMCS.Five.Exterior.Slab.Band
