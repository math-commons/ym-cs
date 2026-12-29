import LevelTiltVolume
/-!
# A fixed positive thermal band pays the smallness requirement at all mesh sizes
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}
variable {p₀ : PhaseConstants} {k : ℕ}
variable {θ σ E : ℝ} {j m : ℕ} {g : Grid D θ k l.val} {S : Shape3}

def PhaseConstants.Band (p₀ : PhaseConstants) (θ : ℝ) :=
  π * θ ≤ 1 ∧ p₀.K * (π * θ)^2 ≤ 1

theorem PhaseConstants.band (p₀ : PhaseConstants) :
    ∃ e, 0 < e ∧ ∀ θ, 0 < θ → θ ≤ e → p₀.Band θ := by
  have h := p₀.coeff
  have i : 0 < p₀.K+1 := by positivity
  have v : 0 < 1/(π * (p₀.K+1)) := by positivity
  refine ⟨_,v,?_⟩
  intro θ hθ b₀
  have a₁ := (le_div_iff₀ (by positivity : 0 < π*(p₀.K+1))).mp b₀
  have u : 0 ≤ π*θ := by positivity
  have q₀ : p₀.K*(π*θ) + π*θ ≤ 1 := by linarith only [a₁]
  have z : π*θ ≤ 1 := by linarith only [q₀,mul_nonneg h.le u]
  refine ⟨z,?_⟩
  rw [sq,← mul_assoc]
  exact mul_le_one₀ (by linarith only [q₀,u]) u z

theorem PhaseConstants.Band.at_grid (p₁ : p₀.Band θ) (g : Grid D θ k l.val) (j : ℕ) :
    (k:ℝ) * (l.val:ℝ)^j ≤ betaAt g.scheme j ∧ (k:ℝ) ≤ betaAt g.scheme j ∧
    p₀.scale k (betaAt g.scheme j) ≤ 1 := by
  have a₁ := fraction g j
  have u : (k:ℝ) ≤ (k:ℝ) * (l.val:ℝ)^j :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast l.prop))
  have h := positive g.scheme j
  have e := a₁.trans (mul_le_of_le_one_left h.le p₁.1)
  refine ⟨e,u.trans e,?_⟩
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ h).mpr (u.trans a₁)) 2)
    p₀.coeff.le).trans p₁.2

#print axioms PhaseConstants.band
#print axioms PhaseConstants.Band.at_grid

end YMCS.Level.PureGuard
