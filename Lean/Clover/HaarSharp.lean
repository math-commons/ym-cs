import HaarLast
/-!
# The logarithmic volume cost from the last chart on every allowed shape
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
variable {ξ η : ℝ} {p₀ : PhaseConstants}
theorem sharp (f : Choice P a h s δ p w r d m)
    (rate : Tent.Rates P h ρ J t η ξ p₀) (ht : 0 < t) :
    ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D → 8*θ ≤ D*t →
    ∀ ε, 0 < ε → ∀ {Q}, Standard Q → ∀ {R}, Q R →
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D θ k l.val) (x : Record) (n : ℕ),
      AtMesh g.scheme R 0 x → Slice.Admitted x.law.a → Charts.Last P ht J ρ h k n x →
      Estimate D θ s ε k R x := by
  obtain ⟨θ₀,pos,work⟩ := rate.base.ready f.space.pos
  refine ⟨min θ₀ (1/π),lt_min pos (by positivity),?_⟩
  intro θ hy cost D hd size ε he Q v R q
  have band := (le_div_iff₀' Real.pi_pos).mp (le_min_iff.mp cost).2
  have hs := f.inner.trans f.nested
  filter_upwards [work θ hy (le_min_iff.mp cost).1 D,high m hd hy,Tent.protect (l:=l) hy hd size,
    eligible (l:=l) (D:=D) f.space.pos hs band,
    last_grid f.space hs rate.base.radius (rate.base.width.trans (half_le_self rate.base.radius.le))
      rate.base.deep rate.base.nn hd hy band he v q ht,
    sandwich (l:=l) hd hy hs he v q p₀.C p₀.decay p₀.coupling.le] with k ready many prot ok low up
  intro g x n e inv last
  have b := links f rate (prot g) many (ready g) (by rw [e.2]; exact (ok g).2.1) e inv last
  exact ⟨(low g x n e inv last).1,up g x e (by rw [e.2]; exact (ok g).1) inv b⟩

#print axioms sharp
end HaarCost

end YMCS.Level.PureGuard
