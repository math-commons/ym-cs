import LevelExtractActual
/-!
# Removing a single scalar shared by all required shapes on each mesh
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
namespace Extract
open Drift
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
variable {h₂ : ℝ} {I₁ : Laws (site γ.scheme R 0)}
open Vacuum.Angular
def tax (l : ℕ+) (B : Schedule) (δ : ℝ) (n i : ℕ) :=
  bulk l δ (betaAt B (n-i)) * (B.count (n-(i+1)):ℝ)^3

def rest (l : ℕ+) (B : Schedule) (R : Shape3) (δ : ℝ) (n : ℕ)
    (X : ℕ → Record) (i : ℕ) :=
  Drift.height (X (i+1)) - Drift.height (X i) - tax l B δ n i * FiveBox.vol R

theorem cell (f : Recorded P a h s δ p w r d n (site γ.scheme R 0)
      (betaAt γ.scheme 0) k I₁ X)
    (co : Charts.ChartsAt P a h s δ p w r d n X ht J ρ k)
    (u : Standard Q) (e : Q R) (hd : 0 < δ) (ph : 0 < h)
    (hi : i < n) (b : Link P a h s δ p w r d i) (j : b.aligned X) :
    Extract.high b ≠ 0 ∧ rest l γ.scheme R δ n X i = shell b := by
  have bottom : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have s₀ := (f.2.2.mesh (S:=γ.scheme) rfl bottom hi.le).2
  have s₁ := (f.2.2.mesh (S:=γ.scheme) rfl bottom hi).1
  rw [j.1,Nat.add_zero] at s₀
  rw [j.2,Nat.add_zero] at s₁
  change b.β = _ at s₀
  change b.M = _ at s₁
  have y := nz f co ph hi.le
  have z := nz f co ph hi
  have inv := f.admitted hi.le
  rw [j.1] at y inv
  rw [j.2] at z
  obtain ⟨a,g⟩ := one b hd ph inv y z
  refine ⟨a,?_⟩
  have vv := congrArg Drift.vol s₁
  rw [volume_box _ u e] at vv
  rw [rest,j.1,j.2,g,vv,s₀,tax]
  ring

#print axioms cell

end Extract

end YMCS.Level.PureGuard
