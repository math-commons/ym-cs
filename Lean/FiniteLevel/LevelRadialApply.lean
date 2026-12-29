import LevelRadialSupport
/-!
# Uniform stationary remainder for every rooted fresh link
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
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
open YMCS.Peak.Lattice
variable {U V W Y : Field M} {C : Schur.Cov M} {A : Field M → ℝ} {G H : Dens M}
  {P : Plan l 1} {n : ℕ} {D : Field M → ℝ} {u v : Space M} {d : ℝ}
open YMCS.AnalyticHistory
open Slice.Continuation.Combined.Axial
theorem change (p : RootChart U e.1 r) (hr : 0 < r) (sm : r ≤ 1/300)
    (hd : 0 ≤ d) (low : d ≤ 2*r^4) (z : AtEdge U Y W e d) (hy : 0 < y) (ha : 0 < a)
    (hw : ‖Vacuum.coord W‖ ≤ y/2) (hv : ‖Vacuum.coord Y‖ ≤ y/2) :
    Change (scaled y (Vacuum.coord W)) (scaled y (Vacuum.coord Y)) e.1 a (sizeCost a y*r^4) (6*d/y) :=
  ⟨half hy hw,half hy hv,vary p hr sm hd low z hy,
    fun i hi => same_slot z y i (fun q => hi (congrArg Prod.fst q)),
    window p hr sm low z.after ha hy,window p hr sm low z.before ha hy⟩

def charge (a y K : ℝ) := 28*(6/y)*sizeCost a y*Mixed.volume (a/2)*K

theorem apply_remainder (old : P.Has n M β C A G) (z : Reads (actionAt P n β A G) H y h)
    (hy : 0 < y) (hm : h ≤ y/2) (ha : 0 < a) (hk : 0 ≤ K) (g : pays ha.le K H)
    (room : AngleRoom 150 h δ) (hr : 0 < r) (sm : r ≤ 1/300) (small : r ≤ δ) :
    RemainderBound C (actionAt P n β A G) r (max 0 (charge a y K)) := by
  intro U Y W e p d hd low edge
  have ready : ∀ V, Moved U V d → ‖Vacuum.coord V‖ ≤ h ∧ lift (Vacuum.coord V) = V := by
    intro V m
    exact room hr small V (fun x i => (p.step hr (by linarith) low m (x,i)).1)
  obtain ⟨hw,lw⟩ := ready W edge.after
  obtain ⟨hv,lv⟩ := ready Y edge.before
  have c := change p hr sm hd low edge hy ha (hw.trans hm) (hv.trans hm)
  have cost := sizeCost_nn a y
  have q := z.bound old hw hv c ha (by positivity) (by positivity) hk g
  rw [lw,lv] at q
  refine q.trans (add_le_add le_rfl (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hd)))
  unfold charge
  ring

#print axioms apply_remainder

end Higher

end YMCS.Level.PureGuard
