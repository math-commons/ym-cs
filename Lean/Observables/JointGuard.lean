import BandTwoBare

/-!
# A single weighted guard and two visible monotonicity losses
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
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

def combined (F : Box) (d : ℕ) (t : ℝ) :=
  3*cost F d (2*t) t (2*t) + cost F d (2*t) (2*(2*t)) t

def midLate (F : Box) (d : ℕ) (t : ℝ) := cost F d (2*t) (2*t) (2*(2*t))

lemma combined_eq (a : Trace F) (h : 0 < t) (d : ℕ) :
    finalCost F d t + (middleCost F d t - midLate F d t) +
    3*(mainCost F d t-nextCost F d t) = 9*mainCost F d t - 2*combined F d t := by
  rw [final_eq a h,middle_eq a h]
  unfold midLate nextCost combined
  ring

lemma costs_order (a : Trace F) (h : 0 < t) (d : ℕ) :
    nextCost F d t ≤ mainCost F d t ∧ midLate F d t ≤ middleCost F d t ∧
    mainCost F d (2*t) ≤ finalCost F d t := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  exact ⟨count_anti a h i i (by linarith) d,count_anti a h i j (by linarith) d,
    count_anti a h j j (by linarith) d⟩

lemma combined_upper (a : Trace F) (h : 0 < t) (w : -b ≤ combined F d t) :
    mainCost F d (2*t) ≤ 9*mainCost F d t + 2*b := by
  obtain ⟨x,y,z⟩ := costs_order a h d
  linarith only [x,y,z,w,combined_eq a h d]

lemma cost_min (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y) (d : ℕ) :
    -(log d)*(d:ℝ) ≤ cost F d t x y := by
  obtain ⟨X,w⟩ := a.lists i j
  have v := miss_nn w h
  rw [miss,sub_nonneg,exp_le_one_iff] at v
  exact mul_le_mul_of_nonneg_right (by linarith only [v] :
    -(log d) ≤ 2*F t x y - F (2*t) x y - log d) (Nat.cast_nonneg _)

#print axioms combined_eq
#print axioms costs_order
#print axioms combined_upper
#print axioms cost_min

end YMCS.Five.Exterior.Slab.Band
