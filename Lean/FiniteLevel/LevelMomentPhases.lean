import LevelMomentOutputs
/-!
# Separate the tilt test from all real log estimates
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

def LocalDisk (p₀ : PhaseConstants) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ) (d i : ℕ)
    (x y : Record) :=
  ∀ {M : Shape} {β : ℝ} {I : Laws (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {F : Dens M}
      (B : Branch l M β 1 A) {E : Branch l M β 1 (candidate i P.t β A G)}
      {W : Comparison.Window l M},
      KernelAt P i G F B E → Physical E W (P.q/2) (√(β/l.val))⁻¹ δ →
      Fits (trimTube W h) p w a → Guards (trimTube W h) a s r →
      Back (trimTube W h) h d → ∀ ht : 0 < β/l.val,
      x = ⟨fine l M,β,I⟩ → y = ⟨M,β/l.val,I.out (trimTube W h).cut ht.le⟩ →
      Nonempty (PhaseDisk p₀ k (trimTube W h) I s (β/l.val))


def LocalDisks (p₀ : PhaseConstants) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → LocalDisk p₀ k P a h s δ p w r d i (X i) (X (i+1))

theorem Recorded.disk_phases {Y : Laws (site γ.scheme R j)}
    (rec₀ : Recorded P a h s δ p w r d n (site γ.scheme R j) (betaAt γ.scheme j) k Y X)
    (funded : p₀.Funded k γ.scheme s σ d) (sz : faces R ≤ 648)
    (links : ∀ i, 0 < i → i ≤ n → Links p₀ s (X i))
    (test : LocalDisks p₀ k P a h s δ p w r d n X) :
    Phases P a h s δ p w r σ d n X := by
  have last : AtMesh γ.scheme R j (X n) := by rw [rec₀.2.1]; exact ⟨rfl,rfl⟩
  intro i hi M β I A G F B E W core input fit guard back pos x y
  obtain ⟨z₀⟩ := test i hi B (F:=F) core input fit guard back pos x y
  have inv := rec₀.admitted hi.le
  rw [x] at inv
  have link := links (i+1) (by omega) hi
  rw [y] at link
  refine z₀.phase inv ?_ pos.le link
  unfold clockAt
  rw [y]
  have at₀ := rec₀.2.2.mesh (S:=γ.scheme) rfl last hi
  rw [y] at at₀
  change p₀.Fits k M s (β/l.val) (σ * (β/l.val) / (l.val:ℝ)^d / 2)
  obtain ⟨m₁,b₁⟩ := at₀
  change M = _ at m₁
  change β / (l.val:ℝ) = _ at b₁
  rw [m₁,b₁]
  exact funded R sz _

#print axioms Recorded.disk_phases

end YMCS.Level.PureGuard
