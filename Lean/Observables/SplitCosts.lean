import SplitPrice

/-!
# The three price windows from two widths per doubling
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
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u J : ℝ}

lemma widths (a : Trace F) (p : 2 ≤ d) (h : 0 < t) (u : Sides F d t (e/64))
    (k : mainCost F d t ≤ e) (w : e ≤ 1/1024) (z : 0 ≤ e) :
    middleCost F d t ≤ 5*e ∧ finalCost F d t ≤ 5*e ∧
    mainCost F d (2*t) ≤ 15*e^2 := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  have b' := rapid a p h i i k (by linarith only [w]) z
  have v := mul_le_mul_of_nonneg_left w z
  have g : middleCost F d t ≤ 25/12*e := by
    rw [middle_eq a h]
    linarith only [b',u.first,k,v,z]
  have c := rapid a p h i j g (by linarith only [w]) (by positivity)
  have f : finalCost F d t ≤ 40/9*e := by
    rw [final_eq a h]
    linarith only [c,u.second,g,v,z]
  refine ⟨by linarith only [g,z],by linarith only [f,z],?_⟩
  exact (rapid a p h j j f (by linarith only [w]) (by positivity)).trans
    (by linarith only [sq_nonneg e])

lemma floors (a : Trace F) (h : 0 < t)
    (u : Sides F d t (e/64)) (v : Sides F d (2*t) (b/64))
    (y : Sides F d (2*(2*t)) (B/64))
    (k : mainCost F d t ≤ e) (r : b ≤ e) (s : B ≤ e) (z : 0 ≤ e) :
    -(5/2)*e ≤ cost F d (2*t) (2*t) (2*t) ∧
    -(5/2)*e ≤ cost F d (2*t) (2*t) (2*(2*t)) ∧
    -(5/2)*e ≤ cost F d (2*t) (2*(2*t)) (2*(2*t)) := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  have l : -(b/64) ≤ middleCost F d t :=
    v.first.trans (count_anti a h i j (by linarith) d)
  have m := v.first.trans (count_anti a i i j (by linarith) d)
  have n : -(B/64) ≤ middleCost F d (2*t) :=
    y.first.trans (count_anti a i j (by positivity) (by linarith) d)
  have w : cost F d (2*(2*t)) (2*(2*t)) (2*(2*t)) ≤ mainCost F d (2*t) :=
    count_anti a i j j (by linarith) d
  rw [middle_eq a h] at l
  rw [middle_eq a i] at n
  refine ⟨by linarith only [l,r,z,k,u.first],by linarith only [m,z,r],?_⟩
  change _ ≤ mainCost F d (2*t)
  linarith only [w,n,z,r,s,v.first]

#print axioms widths
#print axioms floors

end YMCS.Five.Exterior.Slab.Band
