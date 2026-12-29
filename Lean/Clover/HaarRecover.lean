import HaarMargin
/-!
# The positive terminal comparison transfers all five or eight tests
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
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}
open Extract
namespace HaarCost
variable {x : Record} {D θ c b E κ u : ℝ} {R : Shape3} {γ : Grid D θ k l.val}
variable {Q : Shape3 → Prop} {F G : Logs} {σ S z : ℝ} {Y : Shape3 → ℕ → Record}

def sizes (s : ℝ) (n : ℕ) (Y : Shape3 → ℕ → Record) : Logs :=
  fun R => log (capMass s (Y R n))

def Balance (Q : Shape3 → Prop) (s S : ℝ) (n : ℕ) (Y : Shape3 → ℕ → Record) :=
  0 < ‖capTrace s (Y big n)‖ ∧ Weighted Q (sizes s n Y) (readings s n Y big) S

theorem checked (v : Standard Q) (a : 80 ≤ speed γ σ)
    (f : ∀ R, Q R → BeforePrice γ R s h σ d n (Y R))
    (z : Balance Q s (speed γ σ) n Y) (q : Q R) :
    Checked γ R s h σ d n (Y R) := by
  have upper (U : Shape3) (p : Q U) :
      0 < capMass s (Y U n) ∧ γ.scheme.logs k n U ≤ sizes s n Y U + 1 := by
    rw [Level.logs]
    exact upper_log a (norm_pos_iff.mpr (genuine_ne _ _ _ _)) (cap_bound _ _) (f _ p).comparison
  have cen : readings s n Y big ≤ γ.scheme.logs k n big + 1 := by
    rw [Level.logs]
    exact to_center a (norm_pos_iff.mpr (genuine_ne _ _ _ _)) z.1 (upper _ v.center).1
      (f _ v.center).comparison z.2.1
  have cost := each v q γ.scheme (fun U p => (upper U p).2) cen z.2
  rw [Level.logs] at cost
  apply (f R q).close
  rw [PriceAt,(f R q).endGrid.2]
  exact positive_price a (norm_pos_iff.mpr (genuine_ne _ _ _ _)) (upper R q).1
    (f R q).comparison cost

theorem recover (v : Standard Q) (a : 80 ≤ speed γ σ)
    (f : ∀ R, Q R → BeforePrice γ R s h σ d n (Y R))
    (z : Balance Q s (speed γ σ) n Y)
    (count₀ : exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*k:ℕ):ℝ))
    (k₁ : Q = FiveBox.Boxes → 2048*deficit (readings s n Y) ≤ tolerance (2*k))
    (k₂ : Q = Eight → 2048*eightCost (readings s n Y) ≤ tolerance (2*k)) :
    ShapeTest γ s h σ d n := by
  have v₀ : ∀ R, Q R → ReadAt γ s h σ d n (readings s n Y) R :=
    fun R e => ⟨Y R,checked v a f z e,rfl⟩
  refine ⟨_,count₀,?_⟩
  rcases v with h₁|h₂
  · exact Or.inl ⟨k₁ h₁,h₁ ▸ v₀⟩
  exact Or.inr ⟨k₂ h₂,h₂ ▸ v₀⟩

#print axioms checked
#print axioms recover

end HaarCost

end YMCS.Level.PureGuard
