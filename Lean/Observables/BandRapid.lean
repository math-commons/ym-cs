import BandNormalized

/-!
# Uniform quadratic cooling through an absolute count window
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
variable {u : ℝ}

theorem rapid (a : Trace F) (p : 2 ≤ d) (h : 0 < t) (i : 0 < x) (j : 0 < y)
    (k : cost F d t x y ≤ e) (s : e ≤ 5/18) (r : 0 ≤ e) :
    cost F d (2*t) x y ≤ 3/4*e^2 := by
  let f := fun u => F u x y
  let c := gapLog d f (2*t)
  let D := d * exp (-c)
  change c*d ≤ _
  by_cases z : c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg z (Nat.cast_nonneg _)).trans (by positivity)
  have m := (lt_of_not_ge z).le
  obtain ⟨X,b⟩ := a.lists i j
  obtain ⟨W,q⟩ := normalize b h (show 0 < d by omega)
  have g : d - D ≤ 2*(3*e/5)^2 :=
    q.deficit (by positivity) (by linarith only [s]) (excess_le p k s r)
  have w : (2:ℝ) ≤ d := by exact_mod_cast p
  have l : 24/25*d ≤ D := by
    linarith only [g,w,pow_le_pow_left₀ r s 2]
  have y : D * exp c = d := by rw [show D = d * exp (-c) from rfl,mul_assoc,
    ← exp_add,neg_add_cancel,exp_zero,mul_one]
  have v := mul_le_mul_of_nonneg_left (add_one_le_exp c) (show 0 ≤ D by unfold D; positivity)
  linarith only [g,y,v,mul_le_mul_of_nonneg_left l m]

structure Sides (F : Box) (d : ℕ) (t b : ℝ) : Prop where
  first : -b ≤ cost F d (2*t) t (2*t)
  second : -b ≤ cost F d (2*t) (2*(2*t)) t

theorem rapid_step (a : Trace F) (p : 2 ≤ d) (h : 0 < t) (u : Sides F d t b)
    (k : mainCost F d t ≤ e) (r : 64*b ≤ e) (w : e ≤ 1/16) (z : 0 ≤ e) :
    mainCost F d (2*t) ≤ 15/16*e := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  have b' := rapid a p h i i k (by linarith only [w]) z
  have v := mul_le_mul_of_nonneg_left w z
  have g : middleCost F d t ≤ 25/12*e := by
    rw [middle_eq a h]
    linarith only [b',u.first,k,r,v,z]
  have c := rapid a p h i j g (by linarith only [w]) (by positivity)
  have f : finalCost F d t ≤ 40/9*e := by
    rw [final_eq a h]
    linarith only [c,u.second,g,r,v,z]
  exact (rapid a p h j j f (by linarith only [w]) (by positivity)).trans
    (by linarith only [v,z])

#print axioms rapid
#print axioms rapid_step

end YMCS.Five.Exterior.Slab.Band
