import EnergyDifferences

/-!
# One joint lower estimate controls all powers of the two single-word differences
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

def residual (c : ℝ) (K : Table) : Table := fun i j => K (i+1) (j+1) - c*K i j

lemma test_residual (c : ℝ) (K : Table) (u : ι → ℝ) (h k : ι → ℕ) (i j : ℕ) :
    test (residual c K) u h k i j = test K u h k (i+1) (j+1) - c*test K u h k i j := by
  unfold test residual
  simp only [mul_sub,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [add_assoc,add_comm,add_left_comm,mul_left_comm]

lemma Bounded.residual (v : Bounded K) (c : ℝ) : Bounded (Doubling.residual c K) := by
  obtain ⟨C,m⟩ := v
  refine ⟨C+|c| * C,fun i j => (abs_sub _ _).trans (add_le_add (m _ _) ?_)⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (m _ _) (abs_nonneg _)

structure Admissible (c : ℝ) (K : Table) : Prop where
  bounded : Bounded K
  positive : Positive K
  lower : Positive (residual c K)

theorem Admissible.drop (h : Admissible c K) (a b : ℕ) :
    Admissible c (Doubling.drop a b K) := by
  refine ⟨h.bounded.drop _ _,Positive.drop h.positive h.bounded _ _,?_⟩
  have e : residual c (Doubling.drop a b K) = Doubling.drop a b (residual c K) := by
    funext i j
    unfold Doubling.drop residual
    simp only [add_assoc,add_comm]
    ring
  rw [e]
  intro I _ u f g i j
  exact Positive.drop h.lower (h.bounded.residual _) a b u f g i j

lemma Admissible.diagonal (h : Admissible c K) :
    Doubling.drop 1 1 K 0 0 ≤ (1-c)*K 0 0 := by
  have b := Positive.nn h.lower 0 0
  unfold residual at b
  unfold Doubling.drop
  linarith only [b]

def both (K : Table) := drop 2 0 (drop 0 2 K)

theorem Admissible.bound (h : Admissible c K) (e : c ≤ 1) :
    both K 0 0 ≤ (1-c)^2 * K 0 0 := by
  have u : 2*K 1 1 ≤ K 2 0 + K 0 2 := by
    simpa [test] using Positive.compare h.positive (fun _ : Unit => 1) (fun _ => 0) (fun _ => 0)
      1 0 0 1 0 0
  have w := ((h.drop 1 1).diagonal).trans
    (mul_le_mul_of_nonneg_left h.diagonal (sub_nonneg.mpr e))
  rw [sq,mul_assoc]
  refine le_trans ?_ w
  unfold both Doubling.drop
  norm_num
  linarith only [u]

def iterate (K : Table) (n : ℕ) := both^[n] K

lemma Admissible.iterate (h : Admissible c K) (n : ℕ) : Admissible c (Doubling.iterate K n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Doubling.iterate,Function.iterate_succ_apply']
    exact (ih.drop 0 2).drop 2 0

theorem Admissible.powers (h : Admissible c K) (e : c ≤ 1) (n : ℕ) :
    Doubling.iterate K n 0 0 ≤ ((1-c)^2)^n * K 0 0 := by
  induction n with
  | zero => simp [Doubling.iterate]
  | succ n ih =>
    rw [Doubling.iterate,Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ((h.iterate n).bound e).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

#print axioms test_residual
#print axioms Bounded.residual
#print axioms Admissible.drop
#print axioms Admissible.diagonal
#print axioms Admissible.bound
#print axioms Admissible.iterate
#print axioms Admissible.powers

end YMCS.Marked.InfiniteBox.Doubling
