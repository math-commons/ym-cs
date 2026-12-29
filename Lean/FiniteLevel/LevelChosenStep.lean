import LevelChosenFund
/-!
# A single physical choice suffices to pass to the next cap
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
namespace Chosen
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
variable {src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible
theorem Link.interior {K₀ : ℤ} (b₁ : Link P a h s δ p w r d i)
    (c : Buffered P a h s δ p w r u₀ d m)
    (eq : b₁.aligned X) (tall : Tall m (X (i+1)).shape)
    (peak : PeakAt u₀ r σ (X i)) (cost : Surcharge r σ (X i) (X (i+1)))
    (ph : Phase (trimTube b₁.W h) s (b₁.β/l.val) b₁.I b₁.pos.le t) :
    Push l K₀ s σ i (X i) (X (i+1)) ∧ Analyzed (account s σ d X) i t := by
  rcases b₁ with ⟨M,β,I,C,A,G,F,B,E,W,prev,core,window,fit,guard,back,pos⟩
  obtain ⟨xx,yy⟩ := eq
  simp only [Link.input,Link.output] at xx yy
  rw [xx,yy] at cost ⊢
  rw [xx] at peak
  rw [yy] at tall
  have bill := peak.charge cost
  have small := c.inner tall back guard
  constructor
  · let Q := fun J : Laws (fine l M) => J.out (Cut.whole l M) pos.le
    refine ⟨Q,?_,?_,(one_step small I pos.le).trans bill⟩
    · intro J K
      simpa only [one_smul] using (apply_ratio (l:=l) (M:=M) pos.le 1 1 J K)
    have e : (l.val:ℝ) * (β/l.val) = β :=
      mul_div_cancel₀ β (by exact_mod_cast l.ne_zero)
    change Q (RegularCover.observed l 1 K₀ i β _) = RegularCover.observed l 1 K₀ (i+1) (β/l.val) M
    simp only [Q,RegularCover.observed,e,div_one,max_eq_left pos.le]
  obtain ⟨g₀,j₀,lo,mid,hi,accept⟩ := small
  have gd : Noise.Local g₀ r (β/l.val) (exp (-(2*(8*σ)*β))) I (account s σ d X) i := by
    refine ⟨j₀,pos.le,?_,?_,?_⟩
    · simp only [Contour.Guard.peak,hi,lo]
      exact peak
    · change _ ≤ exp (-(8*σ*(X i).coupling))
      rw [xx]
      exact cost
    · change _ = fullMass (X i)
      rw [xx]
      rfl
  refine phase_step gd accept mid ?_ ?_ ?_ ?_ ph
  · change _ = capTrace s (X i)
    rw [xx]
    rfl
  · change _ = capTrace s (X (i+1))
    rw [yy]
    rfl
  · change _ = capMass s (X i)
    rw [xx]
    rfl
  · change _ = capMass s (X (i+1))
    rw [yy]
    rfl

#print axioms Link.interior

end Chosen

end YMCS.Level.PureGuard
