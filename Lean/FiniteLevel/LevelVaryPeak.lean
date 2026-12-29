import LevelVaryDescent
/-!
# Sparse deterministic descent and a paid log for actual cut histories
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

theorem History.descent (hist : History P a δ p w s r k n M β C A G I b b')
    (f : Interior P a h) (bill : Bill P h m z q)
    (move : OneMove S m h q (actionAt P n β A G))
    (part : Correction ht J ρ h β k I (candidate n P.t β A G))
    (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2) :
    Patch.Descent S I m z β k q (changeCost m t J) := by
  have old := hist.endpoints.1
  exact move.descent bill (action_series f bill.deep old)
    (part.frames old hist.admitted f) hJ hy room

open YMCS.Marked.FiniteLevel.FiveBox
variable {i : ℕ} {u₀ : ℝ} {x : Record}

def Repair (P : Plan l 1) (ht : 0 < t) (J ρ h u₀ r : ℝ) (m k : ℕ) (q : ℝ)
    (i : ℕ) (x : Record) :=
  ∃ (C : Schur.Cov x.shape) (A : Field x.shape → ℝ) (G : Dens x.shape),
    P.Has i x.shape x.coupling C A G ∧
    OneMove (collar x.shape u₀ \ Noise.region x.shape r) m h q
      (actionAt P i x.coupling A G) ∧
    Correction ht J ρ h x.coupling k x.law (candidate i P.t x.coupling A G)

theorem Repair.remove (rep : Repair P ht J ρ h u₀ r m k q i x) (f : Interior P a h)
    (bill : Bill P h m z q) (inv : Slice.Admitted x.law.a)
    (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2) :
    Removal u₀ r m k z q (changeCost m t J) x := by
  obtain ⟨C,A,G,old,move,part⟩ := rep
  exact move.descent bill (action_series f bill.deep old)
    (part.frames old inv f) hJ hy room

#print axioms History.descent
#print axioms Repair.remove

end YMCS.Level.PureGuard
