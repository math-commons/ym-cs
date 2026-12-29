import FifthMoment
import AngularInverse
import InnerAngularBall
import FacePrice
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.Vacuum.Forest.Fold
open Slice Comparison YMCS.LatticePaths YMCS.Torus.Vacuum.Germ Prediction
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Ward YMCS.Ward.Path YMCS.Ward.Link
open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost
open YMCS.Degrees YMCS.SeriesGradient
open Slice.Continuation
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε t b ρ L : ℝ}
variable {x y : Site M} {g : Frames M} {μ C : ℝ}

def stepsOf (n : Pair) : ℕ := (∑ i, n.1 i) + ∑ i, n.2 i

lemma plus_steps (n : Pair) (i : Axis) (b : Bool) :
    stepsOf (more n i b) = stepsOf n + 1 := by
  have s (x : Count) : (∑ j, plus x i j) = (∑ j, x j) + 1 := by
    simp [plus,sum_add_distrib,Pi.single_apply]
  cases b <;> simp only [more,stepsOf,Bool.false_eq_true,↓reduceIte,s] <;> omega

lemma steps_mono {n m : Pair} (h : n ≤ m) : stepsOf n ≤ stepsOf m :=
  add_le_add (sum_le_sum fun j _ => h.1 j) (sum_le_sum fun j _ => h.2 j)

lemma rise_pair {n m : Pair} (h : n ≤ m) (d : n ≠ m) :
    ∃ i b, more n i b ≤ m := by
  have e : ¬ (m.1 ≤ n.1 ∧ m.2 ≤ n.2) := fun e => d (le_antisymm h e)
  simp only [Pi.le_def] at e
  push Not at e
  by_cases a : ∀ i, m.1 i ≤ n.1 i
  · obtain ⟨i,p⟩ := e a
    refine ⟨i,true,h.1,fun j => ?_⟩
    by_cases c : j = i
    · subst j; simpa [more,plus] using p
    simpa [more,plus,Pi.single_apply,c,Ne.symm c] using h.2 j
  · push Not at a
    obtain ⟨i,p⟩ := a
    refine ⟨i,false,fun j => ?_,h.2⟩
    by_cases c : j = i
    · subst j; simpa [more,plus] using p
    simpa [more,plus,Pi.single_apply,c,Ne.symm c] using h.1 j

lemma changing_radius (x y : Site M) (n : ℕ) : dirs x n y ≤ dirs x (n+1) y ∧
    stepsOf (dirs x (n+1) y) ≤ stepsOf (dirs x n y) + 12 := by
  have a (k : ℕ) : front n k ≤ front (n+1) k ∧ front (n+1) k ≤ front n k + 2 := by
    unfold front
    omega
  refine ⟨⟨fun _ => (a _).1,fun _ => (a _).1⟩,?_⟩
  have z : ∑ _ : Axis, (2:ℕ) = 6 := by simp [Axis]
  have b (k : Axis → ℕ) :
      (∑ i, front (n+1) (k i)) ≤ (∑ i, front n (k i)) + 6 := by
    rw [← z,← sum_add_distrib]
    exact sum_le_sum fun i _ => (a _).2
  unfold stepsOf dirs back
  dsimp only
  exact (add_le_add (b _) (b _)).trans_eq (by omega)

end
end YMCS.Torus.Vacuum.Forest.Fold
