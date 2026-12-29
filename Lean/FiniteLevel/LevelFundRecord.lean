import LevelFundTrace
/-!
# From phase lifts to the full signed comparison on a thermal history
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
theorem FieldTests.phases (z₁ : FieldTests p₀ D₁ τ k P a h s δ p w r d n X)
    (q₀ : Ratio D₁) (hτ : 0 < τ) (enough : 8*τ^2 ≤ p₀.K)
    (b : Buffered P a h s δ p w r u₀ d m) (nest : s ≤ outer u₀)
    (fund : InnerRates γ s r σ u₀ d m b₀ z q v)
    (output : p₀.Funded k γ.scheme s σ d) (input : p₀.Funded k γ.scheme r σ (d+1))
    {I₁ : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I₁ X)
    (sz : faces R ≤ 648) (links : ∀ i, i < n → Links p₀ (outer u₀) (X i)) :
    Phases P a h s δ p w r σ d n X := by
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  intro i hi M β I A G F B E W core window fit guard back pos x y
  have in₀ := f.2.2.mesh (S:=γ.scheme) rfl last hi.le
  have out₀ := f.2.2.mesh (S:=γ.scheme) rfl last hi
  have m₀ := on_input input sz in₀
  have m₁ := rare (fund.noise R sz _ _ _ ((f.2.2 i hi).previous rfl out₀) out₀)
  have m₂ : 1 ≤ (X (i+1)).coupling := by rw [out₀.2]; exact (output R sz _).high
  have m₃ : Tall m (X (i+1)).shape := by rw [out₀.1]; exact tall_site fund.height _ _
  have inv := f.admitted hi.le
  have link := links i hi
  rw [x] at m₀ inv link
  rw [y] at m₁ m₂ m₃
  have z₂ := z₁ i hi B (F:=F) core window fit guard back pos x y
  have hk := γ.level
  unfold clockAt
  rw [y]
  exact z₂.funded q₀ hτ enough (b.inner m₃ back guard) m₁ link b.choice.inner
    (b.choice.nested.le.trans nest) inv (by omega) m₂ m₀

#print axioms FieldTests.phases

end Joint

end YMCS.Level.PureGuard
