import JointAnchor

/-!
# Equality is forced at both monotonicity steps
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

def squareLoss (F : Box) (d : ℕ) (t : ℝ) := mainCost F d t - nextCost F d t
def midLoss (F : Box) (d : ℕ) (t : ℝ) := middleCost F d t - midLate F d t

lemma JointChain.losses (a : Trace F) (u : JointChain F d R b₀) :
    Tendsto (fun n => squareLoss F d (side R n)) atTop (𝓝 0) ∧
    Tendsto (fun n => midLoss F d (side R n)) atTop (𝓝 0) := by
  let v := fun n => 9*mainCost F d (side R n)+2*b₀ n-mainCost F d (side R (n+1))
  have z := u.square a
  have y : Tendsto v atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((z.const_mul 9).add (u.limit.const_mul 2)).sub
      (z.comp (tendsto_add_atTop_nat 1)))
  have b (n : ℕ) :
      (0 ≤ squareLoss F d (side R n) ∧ squareLoss F d (side R n) ≤ v n) ∧
      (0 ≤ midLoss F d (side R n) ∧ midLoss F d (side R n) ≤ v n) := by
    obtain ⟨i,j,k⟩ := costs_order a (side_pos u.pos n) d
    dsimp only [squareLoss,midLoss,v]
    rw [side_succ]
    refine ⟨⟨sub_nonneg.mpr i,?_⟩,⟨sub_nonneg.mpr j,?_⟩⟩ <;>
      linarith only [i,j,k,combined_eq a (side_pos u.pos n) d,u.guard n]
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
    (fun n => (b n).1.1) (fun n => (b n).1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
    (fun n => (b n).2.1) (fun n => (b n).2.2)⟩

lemma JointChain.central (a : Trace F) (u : JointChain F d R b₀) :
    Tendsto (fun n => nextCost F d (side R n)) atTop (𝓝 0) := by
  simpa [squareLoss] using (u.square a).sub (u.losses a).1

def midCap (d : ℕ) := 3+2*|log d * (d:ℝ)|

lemma JointChain.bounded (a : Trace F) (u : JointChain F d R b₀) (n : ℕ) :
    |middleCost F d (side R n)| ≤ midCap d := by
  have h := side_pos u.pos n
  have i := mul_pos two_pos h
  have j := mul_pos two_pos i
  have p := (costs_order a h d).1
  have y := u.ceiling a n
  unfold nextCost at p
  rw [abs_le,midCap]
  constructor
  · unfold middleCost
    linarith only [cost_min a h i j d,le_abs_self (log d*(d:ℝ)),abs_nonneg (log d*(d:ℝ))]
  rw [middle_eq a h]
  linarith only [cost_min a i h i d,le_abs_self (log d*(d:ℝ)),p,y]

#print axioms JointChain.losses
#print axioms JointChain.central
#print axioms JointChain.bounded

end YMCS.Five.Exterior.Slab.Band
