import LevelMomentReady
/-!
# Single real correction at each positive depth, including the last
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

def Outputs (P : Plan l 1) (ht : 0 < t) (J ρ h u₀ s r : ℝ) (m k : ℕ) (q price : ℝ)
    (n : ℕ) (X : ℕ → Record) :=
  ∀ i, 0 < i → i ≤ n →
    ∃ (C : Schur.Cov (X i).shape) (A : Field (X i).shape → ℝ) (G : Dens (X i).shape),
      P.Has i (X i).shape (X i).coupling C A G ∧
      Correction ht J ρ h (X i).coupling k (X i).law (candidate i P.t (X i).coupling A G) ∧
      Growth (actionAt P i (X i).coupling A G) s (X i).coupling (X i).law k price price ∧
      (i < n → OneMove (collar (X i).shape u₀ \ Noise.region (X i).shape r) m h q
        (actionAt P i (X i).coupling A G))

theorem Outputs.repairs (out : Outputs P ht J ρ h u₀ s r m k q b n X) :
    LocalRepairs P ht J ρ h u₀ r m k q n X := by
  intro i hi more
  obtain ⟨C,A,G,old,part,_,move⟩ := out i hi more.le
  exact ⟨C,A,G,old,move more,part⟩

def Links (p₀ : PhaseConstants) (s : ℝ) (x : Record) :=
  Forest.LinkBall (cappedWeight s x.law) x.coupling p₀.C (p₀.κ+2*p₀.c^2)

theorem Outputs.link (out : Outputs P ht J ρ h u₀ s r b₀ k q p₀.C n X)
    (hi : 0 < i) (stop : i ≤ n) (c : Buffered P a h s δ p w r u₀ d m)
    (rates : ComparisonRates P h ρ J η p₀) (ready : Ready γ h η p₀)
    (height : m ≤ γ.scheme.H) (cost : p₀.Funded k γ.scheme s σ d) (sz : faces R ≤ 648)
    (inv : Slice.Admitted (X i).law.a) (mesh : AtMesh γ.scheme R j (X i)) :
    Links p₀ s (X i) := by
  obtain ⟨C,A,G,old,part,growth,_⟩ := out i hi stop
  have tall : Tall m (X i).shape := by rw [mesh.1]; exact tall_site height _ _
  have cover := (c.choice.cover _ tall).trans (tube_mono (half_le_self c.choice.space.pos.le))
  have cap : 16 ≤ s*(X i).coupling := by rw [mesh.2]; exact (cost R sz j).cap
  have level := ready j
  rw [← mesh.2] at level
  refine growth.link old inv c.choice.space part rates.lower cover (c.choice.inner.trans
    c.choice.nested) cap rates.radius (rates.width.trans (half_le_self rates.radius.le))
    rates.deep rates.nn level.1 level.2.1 rates.price ?_
  rw [add_mul η]
  exact add_le_add_left level.2.2 _

#print axioms Outputs.repairs
#print axioms Outputs.link

end YMCS.Level.PureGuard
