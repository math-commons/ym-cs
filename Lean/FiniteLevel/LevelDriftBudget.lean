import LevelDriftSites
/-!
# A telescoping allowance for every history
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

variable {w ξ D₁ τ : ℝ}
namespace Drift
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
variable {src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible
open Chosen
variable {m₂ : ℕ} {K₁ h₁ : ℝ}
variable {α₁ D : ℝ}
def unitCost (l : ℕ+) (δ D β : ℝ) (k : ℕ) :=
  48*δ^2*D^2*k^2/((l.val:ℝ)*β)

def reserve (l : ℕ+) (ξ δ D : ℝ) (k : ℕ) (x : Record) :=
  3*vol x.shape*(2*ξ+unitCost l δ D x.coupling k)

theorem spend (hl : 2 ≤ l.val) (pos : 0 < ξ) (hn : 0 ≤ K) (cost : K ≤ D)
    (hb : 0 < β) {I : Laws (fine l M)} {O : Laws M} :
    Tariff.fee ξ l M δ K β k ≤ reserve l ξ δ D k ⟨fine l M,β,I⟩ -
      reserve l ξ δ D k ⟨M,β/l.val,O⟩ := by
  have m : 0 ≤ vol M := Nat.cast_nonneg _
  have h : unitCost l δ K β k ≤ unitCost l δ D β k := by
    unfold unitCost
    gcongr
  have j : unitCost l δ D (β/l.val) k = l.val * unitCost l δ D β k := by
    unfold unitCost
    field_simp
  change (Fintype.card (Free l M):ℝ)*(2*ξ+unitCost l δ K β k) ≤
    3*vol (fine l M)*(2*ξ+unitCost l δ D β k) - 3*vol M*(2*ξ+unitCost l δ D (β/l.val) k)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Nat.cast_nonneg _))
  rw [mode_step,volume_step,j]
  have a := scalar (by exact_mod_cast hl : 2 ≤ (l.val:ℝ)) (show 0 ≤ 2*ξ by positivity)
    (show 0 ≤ unitCost l δ D β k by unfold unitCost; positivity)
  linarith only [mul_le_mul_of_nonneg_right a m]

#print axioms spend

end Drift

end YMCS.Level.PureGuard
