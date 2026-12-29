import LevelVaryPeak
/-!
# Removal on any physical record with one competitor at each positive depth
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
variable {L : Finset (Site M × Axis)}
variable {u v : Space M} {δ q : ℝ} {F : Field M → ℝ} {G : Dens M}
  {P : Plan l 1} {n m : ℕ}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
open YMCS.Contour
variable {J t ρ z s p w b : ℝ} {k : ℕ} {I : Laws M} {D : Field M → ℝ}
variable {S : Set (Field M)} {ht : 0 < t} {b' : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
variable {i d b₀ j : ℕ} {u₀ σ θ D₀ : ℝ} {X : ℕ → Record}
  {R : Shape3} {γ : Grid D₀ θ k l.val}

theorem Recorded.admitted {k' : ℤ} (f : Recorded P a h s δ p w r d n M β k' I X)
    (hi : i ≤ n) : Slice.Admitted (X i).law.a := by
  induction i with
  | zero => rw [f.1]; exact Slice.signed _ _
  | succ i ih =>
    have step {x y : Record} (u₀ : Passage P a h s δ p w r d i x y)
        (inv : Slice.Admitted x.law.a) : Slice.Admitted y.law.a := by
      cases u₀ with
      | @push M β I A G F B E W core fiber fit guard back pos =>
        exact (trimTube W h).closed inv pos.le
    exact step (f.2.2 i hi) (ih (by omega))

def LocalRepairs (P : Plan l 1) (ht : 0 < t) (J ρ h u₀ r : ℝ) (m k : ℕ) (q : ℝ)
    (n : ℕ) (X : ℕ → Record) :=
  ∀ i, 0 < i → i < n → Repair P ht J ρ h u₀ r m k q i (X i)

theorem Recorded.remove (f : Recorded P a h s δ p w r d n M β k I X)
    (c : Buffered P a h s δ p w r u₀ d m) (bill : Bill P h b₀ z q)
    (rep : LocalRepairs P ht J ρ h u₀ r b₀ k q n X) (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2) :
    InnerRemoval u₀ r b₀ k z q (changeCost b₀ t J) n X :=
  fun i pos hi => (rep i pos hi).remove c.choice.space bill (f.admitted hi.le) hJ hy room

#print axioms Recorded.admitted
#print axioms Recorded.remove

end YMCS.Level.PureGuard
