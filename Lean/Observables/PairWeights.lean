import EnergyUnbounded
import EssentialThreshold

/-!
# Positive moment tests concentrated near a specified transfer value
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

def act (a : ℝ) (p q : ℕ) (K : Table) : Table := fun i j =>
  K i j - K (i+p+p) (j+q+q) + (1-a^2)*K i j + (2*a)*K (i+p) (j+q)

lemma act_entry (a : ℝ) (p q : ℕ) (K : Table) (i j : ℕ) :
    act a p q K i j = (2-a^2)*K i j + (2*a)*K (i+p) (j+q) - K (i+p+p) (j+q+q) := by
  unfold act
  ring

lemma under_test (a : ℝ) (p q : ℕ) (K : Table) (u : ι → ℝ) (h k : ι → ℕ) :
    test (act a p q K) u h k = act a p q (test K u h k) := by
  funext i j
  unfold test act
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [add_assoc,add_left_comm,add_comm]
  ring

structure Cone (K : Table) : Prop where
  pos : Positive K
  bdd : Bounded K

theorem Cone.closed (w : Cone K) (i : 0 ≤ a₀) (j : a₀ ≤ 1) (p q : ℕ) :
    Cone (act a₀ p q K) := by
  have e : 0 ≤ 1-a₀^2 := sub_nonneg.mpr (pow_le_one₀ i j)
  have y := w.bdd
  constructor
  · intro I _ u h k x z
    rw [under_test,act]
    have d := Positive.decrease w.pos y u h k x z (p+p) (q+q)
    rw [← add_assoc,← add_assoc z] at d
    exact add_nonneg (add_nonneg (sub_nonneg.mpr d)
      (mul_nonneg e (w.pos u h k _ _))) (mul_nonneg (by positivity) (w.pos u h k _ _))
  obtain ⟨C,m⟩ := y
  refine ⟨C+C+|1-a₀^2| * C+|2*a₀| * C,fun x z => ?_⟩
  unfold act
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (m _ _) (m _ _))) ?_)) ?_)
  all_goals
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (m _ _) (abs_nonneg _)

def step (a : ℝ) (K : Table) := act a 1 0 (act a 0 1 K)

lemma Cone.step (w : Cone K) (i : 0 ≤ a₀) (j : a₀ ≤ 1) : Cone (SpectralPair.step a₀ K) :=
  (w.closed i j 0 1).closed i j 1 0

#print axioms act_entry
#print axioms under_test
#print axioms Cone.closed
#print axioms Cone.step

end YMCS.Marked.InfiniteBox.SpectralPair
