import LevelRepeatAll
/-!
# An angular threshold valid at every thermal mesh
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Repeat
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {l : ℕ+} {M : Shape} {β h δ t ε K J : ℝ} {k : ℕ} {P : Plan l 1}
  {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
  {G : Dens (fine l M)} {F : Dens M}
  {i : ℕ} {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate i P.t β A G)}
  {V : Field M} {U : Field (fine l M)} {m H : ℝ}
open Weighted
variable {I : Laws (fine l M)} {a b d ρ θ D₀ : ℝ} {ht : 0 < t} {γ : Grid D₀ θ k l.val}
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open Real
theorem charge (g : Grid D₀ θ k l.val) (j : ℕ) (u : 0 ≤ K) (b : K*(π*θ) ≤ ε/4) :
    K*k/betaAt g.scheme j ≤ ε/4 := by
  have e : (k:ℝ) ≤ π*θ * betaAt g.scheme j :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg k)
      (one_le_pow₀ (show (1:ℝ) ≤ l.val by exact_mod_cast g.dil.le))) (fraction g j)
  rw [div_le_iff₀ (PureGuard.positive _ _)]
  exact (mul_le_mul_of_nonneg_left e u).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right b (PureGuard.positive _ _).le)

theorem thermal (u : 0 ≤ K) (he : 0 < ε) :
    ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → K*(π*θ) ≤ ε/4 := by
  refine ⟨(ε/4)/((1+K)*π),by positivity,?_⟩
  intro θ h f
  have y := (le_div_iff₀ (by positivity)).mp f
  linarith [show 0 ≤ π*θ by positivity]

#print axioms charge
#print axioms thermal

end Repeat

end YMCS.Level.PureGuard
