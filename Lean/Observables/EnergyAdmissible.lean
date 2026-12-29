import EnergyTest

/-!
# The cluster Gram table satisfies both translation inequalities in the physical theory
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

open Torus
open ThermalBound (Scalar)
open Space Half
open CommonTime (excited invariant Gap)
variable {m : ℕ} {P Q : Plan m} {w : StateWord} {L d e f g : ℝ}
variable {U : Period → E →L[ℂ] E}

lemma form_le (A : CommonTime.Flow E) (t : ℝ≥0) (x : E) : form A t x ≤ ‖x‖^2 := by
  rw [sq]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.contract _ _) (norm_nonneg _)))

lemma gram_bounded (v : ℕ → E) (h : ∀ i, gram v i i ≤ gram v 0 0) :
    Bounded (gram v) := by
  have u (i : ℕ) : ‖v i‖ ≤ ‖v 0‖ :=
    le_of_sq_le_sq (by rw [← gram_self,← gram_self];exact h i) (norm_nonneg _)
  exact ⟨‖v 0‖*‖v 0‖,fun i j => (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul (u j) (u i) (norm_nonneg _) (norm_nonneg _)))⟩

variable [CompleteSpace E]

lemma norm_limit (p : Scalar l r) (a : Action φ U) (g : Theory l A φ)
    (o : 0 < μ) (z : Gap A μ) (q : Room w.data B) (s : ℝ≥0) (u : ι → ℝ)
    (h k : ι → ℕ) (i j : ℕ) :
    Tendsto (fun L => ‖trial φ w s u h k i j L‖^2) atTop
      (𝓝 (test (gram (vectors A φ q s)) u h k i j)) := by
  simpa only [zero_smul,form_zero,add_zero] using trial_limit p a g o z q s u h k i j 0

lemma controlled_table (p : Scalar l r) (a : Action φ U) (g : Theory l A φ)
    (o : 0 < μ) (z : Gap A μ) (q : Room w.data B) (s : ℝ≥0) :
    Bounded (gram (vectors A φ q s)) := by
  let u : Unit → ℝ := fun _ => 1
  let h : Unit → ℕ := fun _ => 0
  refine gram_bounded _ fun i => ?_
  have b := le_of_tendsto_of_tendsto
    (trial_limit p a g o z q s u h h 0 0 i)
    (norm_limit p a g o z q s u h h 0 0)
    (Eventually.of_forall fun _ => form_le _ _ _)
  simpa [test,u,h] using b

theorem admissible (p : Scalar l r) (a : Action φ U) (g : Theory l A φ)
    (o : 0 < μ) (z : Gap A μ) (q : Room w.data B) (e : Lower A s c) :
    Admissible c (gram (vectors A φ q s)) := by
  refine ⟨controlled_table p a g o z q s,?_,?_⟩
  · intro I _ u h k i j
    exact ge_of_tendsto' (norm_limit p a g o z q s u h k i j) fun _ => sq_nonneg _
  intro I _ u h k i j
  rw [test_residual]
  have m := trial_limit p a g o z q s u h k i j 1
  simp only [one_smul] at m
  exact sub_nonneg.mpr (le_of_tendsto_of_tendsto
    ((norm_limit p a g o z q s u h k i j).const_mul c) m (Eventually.of_forall fun _ => e _))

#print axioms form_le
#print axioms gram_bounded
#print axioms norm_limit
#print axioms controlled_table
#print axioms admissible

end YMCS.Marked.InfiniteBox.Doubling
