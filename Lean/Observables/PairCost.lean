import PairWeights

/-!
# Bounding the cost of localizing both independent transfer values
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.SpectralPair

open Doubling
variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

variable {a₀ δ : ℝ}

def cost (a : ℝ) (p q : ℕ) (K : Table) : Table :=
  fun i j => K (i+p+p) (j+q+q) - 2*a*K (i+p) (j+q) + a^2*K i j

lemma cost_nn (z : Positive K) (a : ℝ) (p q i j : ℕ) : 0 ≤ cost a p q K i j := by
  have h := z (fun b : Bool => if b then 1 else -a) (fun b => if b then p else 0)
    (fun b => if b then q else 0) i j
  simp only [test,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,add_zero] at h
  unfold cost
  linarith only [h]

lemma three_terms (z : Positive K) (a : ℝ) :
    cost (a^2) 1 1 K 0 0 ≤ 2 * cost a 1 0 K 0 2 + 2 * a^2 * cost a 0 1 K 0 0 := by
  have b := z ![1,-2*a,a^2] ![1,0,0] ![1,1,0] 0 0
  norm_num [test,Fin.sum_univ_succ] at b
  norm_num [cost]
  linarith only [b]

lemma product_cost (w : Cone K) (a : ℝ) (i : 0 ≤ a) (j : a ≤ 1) :
    cost (a^2) 1 1 K 0 0 ≤ 2*(cost a 1 0 K 0 0 + cost a 0 1 K 0 0) := by
  have z := cost_nn (Positive.drop w.pos w.bdd 0 2) a 1 0 0 0
  have y := cost_nn w.pos a 0 1 0 0
  have p := three_terms w.pos a
  have q : 0 ≤ 1-a^2 := sub_nonneg.mpr (pow_le_one₀ i j)
  have j := mul_nonneg q y
  norm_num [cost,Doubling.drop] at z p j ⊢
  linarith only [z,p,j]

theorem step_loss (w : Cone K) (i : 0 ≤ a₀) (j : a₀ ≤ 1) :
    step a₀ K 0 0 ≤ 4*K 0 0 - cost (a₀^2) 1 1 K 0 0 / 2 := by
  have e := cost_nn (w.closed i j 0 1).pos a₀ 1 0 0 0
  have f := cost_nn (w.closed i j 1 0).pos a₀ 0 1 0 0
  have y := product_cost w a₀ i j
  norm_num [cost,step,act] at e f y ⊢
  linarith only [e,f,y]

#print axioms cost_nn
#print axioms three_terms
#print axioms product_cost
#print axioms step_loss

end YMCS.Marked.InfiniteBox.SpectralPair
