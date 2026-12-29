import BandCount

/-!
# Two transverse inequalities and a one-step estimate independent of the rank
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

def mainCost (F : Box) (d : ℕ) (t : ℝ) := cost F d t (2*t) (2*t)
def middleCost (F : Box) (d : ℕ) (t : ℝ) := cost F d t (2*t) (2*(2*t))
def finalCost (F : Box) (d : ℕ) (t : ℝ) := cost F d t (2*(2*t)) (2*(2*t))

lemma middle_eq (a : Trace F) (h : 0 < t) (d : ℕ) :
    middleCost F d t = 2*mainCost F d t + cost F d (2*t) (2*t) (2*t) -
      2*cost F d (2*t) t (2*t) := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  unfold mainCost middleCost cost
  rw [a.turn h i j,a.turn i i j,a.turn h i i]
  ring

lemma final_eq (a : Trace F) (h : 0 < t) (d : ℕ) :
    finalCost F d t = 2*middleCost F d t + cost F d (2*t) (2*t) (2*(2*t)) -
      2*cost F d (2*t) (2*(2*t)) t := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  unfold middleCost finalCost cost
  rw [a.turn i j h,a.turn j j h,a.turn i j j]
  ring

def cap : ℝ := 1/16384

structure Guards (F : Box) (d : ℕ) (t b : ℝ) : Prop where
  square : -b ≤ cost F d (2*t) t t
  first : -b ≤ cost F d (2*t) t (2*t)
  second : -b ≤ cost F d (2*t) (2*(2*t)) t

lemma step_wide (a : Trace F) (p : 0 < d) (h : 0 < t) (u : Guards F d t b)
    (k : mainCost F d t ≤ e) (r : b ≤ e) (w : e ≤ cap) (z : 0 ≤ e) :
    middleCost F d t ≤ 5*e ∧ finalCost F d t ≤ 13*e := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  unfold cap at w
  have b' := count_cool a p h i i k (by linarith only [w])
  have v := mul_le_mul_of_nonneg_left w z
  have g : middleCost F d t ≤ 5*e := by
    rw [middle_eq a h]
    linarith only [b',u.first,k,r,v,z]
  have c := count_cool a p h i j g (by linarith only [w])
  refine ⟨g,?_⟩
  rw [final_eq a h]
  linarith only [c,u.second,g,r,v,z]

theorem step_main (a : Trace F) (p : 0 < d) (h : 0 < t) (u : Guards F d t b)
    (k : mainCost F d t ≤ e) (r : b ≤ e) (w : e ≤ cap) (z : 0 ≤ e) :
    mainCost F d (2*t) ≤ e/2 := by
  have j : 0 < 2*(2*t) := by positivity
  have v := (step_wide a p h u k r w z).2
  unfold cap at w
  exact (count_cool a p h j j v (by linarith only [w])).trans
    (by linarith only [mul_le_mul_of_nonneg_left w z,z])

#print axioms middle_eq
#print axioms final_eq
#print axioms step_wide
#print axioms step_main

end YMCS.Five.Exterior.Slab.Band
