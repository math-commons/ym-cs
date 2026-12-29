import LevelFundPay
/-!
# A real phase lift at every recorded cut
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
namespace Joint
open Tent
def FieldTest (p₀ : PhaseConstants) (D₁ τ : ℝ) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ) (d i : ℕ)
    (x y : Record) :=
  ∀ {M : Shape} {β : ℝ} {I : Laws (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {F : Dens M}
      (B : Branch l M β 1 A) {E : Branch l M β 1 (candidate i P.t β A G)}
      {W : Comparison.Window l M},
      KernelAt P i G F B E → Physical E W (P.q/2) (√(β/l.val))⁻¹ δ →
      Fits (trimTube W h) p w a → Guards (trimTube W h) a s r →
      Back (trimTube W h) h d → ∀ ht : 0 < β/l.val,
      x = ⟨fine l M,β,I⟩ → y = ⟨M,β/l.val,I.out (trimTube W h).cut ht.le⟩ →
      HasLift p₀ k D₁ τ (trimTube W h) I s (β/l.val) β


def FieldTests (p₀ : PhaseConstants) (D₁ τ : ℝ) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → FieldTest p₀ D₁ τ k P a h s δ p w r d i (X i) (X (i+1))


lemma rare (z₀ : Surcharge r σ x (X i)) :
    (Noise.law (X i).shape (X i).coupling).real (Noise.failure (X i).shape r) ≤ 1/2 := by
  have eq : exp (-(2*(8*σ)*x.coupling)) = exp (-(8*σ*x.coupling))^2 := by
    rw [sq,← exp_add]
    congr 1
    ring
  unfold Surcharge at z₀
  rw [eq] at z₀
  linarith only [z₀,sq_nonneg (exp (-(8*σ*x.coupling))-1/2)]

theorem on_input (f : p₀.Funded k γ.scheme r σ (d+1))
    (sz : faces R ≤ 648) (mesh : AtMesh γ.scheme R j x) :
    p₀.Fits k x.shape r x.coupling (σ * (x.coupling/l.val) / (l.val:ℝ)^d / 2) := by
  rw [mesh.1,mesh.2]
  have e := f R sz j
  rw [show (γ.scheme.ell:ℝ) = l.val from rfl,pow_succ] at e
  convert e using 1
  ring

#print axioms rare
#print axioms on_input

end Joint

end YMCS.Level.PureGuard
