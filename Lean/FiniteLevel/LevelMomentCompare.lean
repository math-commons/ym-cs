import LevelMomentVacuum
/-!
# A single real chart handles peak, moment, and terminal ceiling along a history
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

theorem Recorded.compare_outputs (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (rates : ComparisonRates P h ρ J η p₀) (ready : Ready γ h η p₀)
    (fund : InnerRates γ s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded k γ.scheme s σ d) (sz : faces R ≤ 648)
    {Y : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k Y X)
    (out : Outputs P ht J ρ h u₀ s r b₀ k q p₀.C n X)
    (ph : LocalDisks p₀ k P a h s δ p w r d n X) : BeforePrice γ R s h σ d n X ∧
      (0 < n → capMass s (X n) ≤ vacuumSize (X n) * exp (p₀.C * (216*(γ.scheme.H:ℝ)^3))) := by
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have link (i) (hi : 0 < i) (stop : i ≤ n) : Links p₀ s (X i) :=
    out.link hi stop c rates ready fund.height cost sz (f.admitted stop)
      (f.2.2.mesh (S:=γ.scheme) rfl last stop)
  have phases := f.disk_phases (γ:=γ) cost sz link ph
  refine ⟨⟨last,?_,f.sparse_checked c bill rates.nn rates.radius rates.width fund sz
    out.repairs phases⟩,?_⟩
  · have e := f.interior c fund sz (f.remove c bill out.repairs rates.nn rates.radius
      rates.width) phases
    have u := (Contour.Route.chain e.1).absolute
    rw [mul_assoc,reset,last.2] at u
    have src := f.original (S:=γ.scheme) rfl σ
    rw [Nat.add_zero] at src
    rw [src]
    exact u
  intro hn
  have l₀ : Forest.count (X n).shape ≤ 216*(γ.scheme.H:ℝ)^3 := by
    rw [last.1]
    simpa using site_volume γ.scheme R 0 sz
  have pos : 0 ≤ (X n).coupling := by rw [last.2]; exact (positive _ _).le
  refine ((link n hn le_rfl).vacuum (c.choice.inner.trans c.choice.nested) pos).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left l₀ p₀.error)) (norm_nonneg _)

#print axioms Recorded.compare_outputs

end YMCS.Level.PureGuard
