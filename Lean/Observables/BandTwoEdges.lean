import BandTwo

/-!
# The lower readings on the two square time intervals follow from the first rectangle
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

lemma lower_corner (a : Trace F) (u : Sides F d t b) (v : Sides F d (2*t) z)
    (h : 0 < t) (k : mainCost F d t ≤ e) (r : b ≤ e) (w : z ≤ e) (p : 0 ≤ e) :
    |mainCost F d t| ≤ 2*e ∧ |cost F d (2*t) (2*t) (2*t)| ≤ 5*e := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  have m : -z ≤ middleCost F d t :=
    v.first.trans (count_anti a h i j (by linarith) d)
  have l : cost F d (2*t) (2*t) (2*t) ≤ mainCost F d t :=
    count_anti a h i i (by linarith) d
  rw [middle_eq a h] at m
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [m,l,k,r,w,p,u.first]

theorem TwoChain.close (a : Trace F) (u : TwoChain F d R b₀) (p : 0 < e) :
    ∀ᶠ n in atTop, |mainCost F d (side R n)| ≤ 2*e ∧
      |cost F d (side R (n+1)) (side R (n+1)) (side R (n+1))| ≤ 5*e := by
  have w := u.limit.eventually (gt_mem_nhds p)
  filter_upwards [u.shrink a p,w,(tendsto_add_atTop_nat 1).eventually w] with n k i j
  have v := u.guard (n+1)
  rw [side_succ] at v ⊢
  exact lower_corner a (u.guard n) v (side_pos u.pos n) ((le_max_left _ _).trans k) i.le j.le p.le

def nextCost (F : Box) (d : ℕ) (t : ℝ) := cost F d (2*t) (2*t) (2*t)

theorem TwoChain.readings (a : Trace F) (u : TwoChain F d R b₀) :
    Tendsto (fun n => mainCost F d (side R n)) atTop (𝓝 0) ∧
    Tendsto (fun n => nextCost F d (side R n)) atTop (𝓝 0) := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro e p
    filter_upwards [u.close a (show 0 < e/3 by positivity)] with n f
    rw [Real.dist_eq,sub_zero]
    linarith only [f.1,p]
  apply Metric.tendsto_nhds.mpr
  intro e p
  filter_upwards [u.close a (show 0 < e/6 by positivity)] with n f
  rw [Real.dist_eq,sub_zero,nextCost]
  rw [side_succ] at f
  linarith only [f.2,p]

#print axioms lower_corner
#print axioms TwoChain.close
#print axioms TwoChain.readings

end YMCS.Five.Exterior.Slab.Band
