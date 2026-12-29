import PairCost

/-!
# A missing product value forces exponential contraction of both peak weights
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

def defect (a δ : ℝ) (K : Table) : Table :=
  fun i j => K (i+1+1) (j+1+1) - 2*a*K (i+1) (j+1) + (a^2-δ^2)*K i j

lemma defect_eq (a δ : ℝ) (K : Table) (i j : ℕ) :
    defect a δ K i j = cost a 1 1 K i j - δ^2*K i j := by
  unfold defect cost
  ring

lemma defect_bdd (y : Bounded K) (a δ : ℝ) : Bounded (defect a δ K) := by
  obtain ⟨C,b⟩ := y
  refine ⟨C+|2*a| * C + |a^2-δ^2| * C,fun i j => ?_⟩
  unfold defect
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (b _ _) ?_)) ?_)
  all_goals
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (b _ _) (abs_nonneg _)

lemma defect_test (a δ : ℝ) (K : Table) (u : ι → ℝ) (h k : ι → ℕ) :
    test (defect a δ K) u h k = defect a δ (test K u h k) := by
  funext i j
  unfold test defect
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [add_assoc,add_comm,add_left_comm]
  ring

lemma commute (a δ b : ℝ) (p q : ℕ) (K : Table) :
    defect a δ (act b p q K) = act b p q (defect a δ K) := by
  funext i j
  unfold defect act
  simp only [add_assoc,add_left_comm,add_comm]
  ring

structure Exclusion (K : Table) (a δ : ℝ) : Prop where
  good : Cone K
  missing : Positive (defect (a^2) δ K)
  nn : 0 ≤ a
  unit : a ≤ 1

lemma Exclusion.next (z : Exclusion K a₀ δ) : Exclusion (step a₀ K) a₀ δ := by
  have y : Cone (defect (a₀^2) δ K) := ⟨z.missing,defect_bdd z.good.bdd _ _⟩
  refine ⟨z.good.step z.nn z.unit,?_,z.nn,z.unit⟩
  rw [step,commute,commute]
  exact (y.step z.nn z.unit).pos

def factor (δ : ℝ) := 2-δ^2/8

lemma factor_le (p : 0 < δ) : factor δ < 2 := sub_lt_self _ (by positivity)

lemma factor_nn (p : 0 ≤ δ) (j : δ ≤ 1) : 0 ≤ factor δ := by
  unfold factor
  linarith only [pow_le_one₀ p j (n:=2)]

theorem Exclusion.shrink (z : Exclusion K a₀ δ) :
    step a₀ K 0 0 ≤ (factor δ)^2 * K 0 0 := by
  have v := Positive.nn z.missing 0 0
  rw [defect_eq] at v
  refine (step_loss z.good z.nn z.unit).trans ?_
  have b : 4-δ^2/2 ≤ (factor δ)^2 := by unfold factor; linarith only [sq_nonneg (δ^2)]
  exact le_trans (by linarith only [v] : _ ≤ (4-δ^2/2)*K 0 0)
    (mul_le_mul_of_nonneg_right b (Positive.nn z.good.pos _ _))

theorem Exclusion.iterate (z : Exclusion K a₀ δ) (n : ℕ) :
    ((step a₀)^[n] K) 0 0 ≤ ((factor δ)^2)^n * K 0 0 := by
  induction n generalizing K with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,pow_succ,mul_assoc]
    exact (ih z.next).trans (mul_le_mul_of_nonneg_left z.shrink (by positivity))

#print axioms defect_eq
#print axioms defect_bdd
#print axioms defect_test
#print axioms commute
#print axioms Exclusion.next
#print axioms factor_le
#print axioms factor_nn
#print axioms Exclusion.shrink
#print axioms Exclusion.iterate

end YMCS.Marked.InfiniteBox.SpectralPair
