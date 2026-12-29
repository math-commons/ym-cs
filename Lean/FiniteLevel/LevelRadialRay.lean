import LevelRadialRead
/-!
# A finite difference controlled by the actual Schur quadratic limit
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
theorem ray (old : P.Has n M β C A G) (u : Space M) :
    Tendsto (fun s : ℝ => actionAt P n β A G (lift (s • u)) / s^2)
      (𝓝[>] 0) (𝓝 (linearEnergy C u)) := by
  have sub : Set.Ioi (0:ℝ) ⊆ {0}ᶜ := fun _ e => ne_of_gt e
  have f := (Plan.hessian old u).mono_left (nhdsWithin_mono 0 sub)
  refine (f.div_const 2).congr' (Eventually.of_forall fun s => ?_)
  ring

lemma diff_ray (old : P.Has n M β C A G) (u v : Space M) :
    Tendsto (fun s : ℝ => deltaAt (actionAt P n β A G) u v s / s^2)
      (𝓝[>] 0) (𝓝 (linearEnergy C u - linearEnergy C v)) := by
  simpa only [deltaAt,sub_div] using (ray old u).sub (ray old v)

theorem Reads.bound (old : P.Has n M β C A G) (z : Reads (actionAt P n β A G) H y h)
    (hu : ‖u‖ ≤ h) (hv : ‖v‖ ≤ h)
    (c : Change (scaled y u) (scaled y v) o a b ε)
    (ha : 0 < a) (hb : 0 ≤ b) (he : 0 ≤ ε) (hk : 0 ≤ K) (g : pays ha.le K H) :
    actionAt P n β A G (lift u) - actionAt P n β A G (lift v) ≤
      linearEnergy C u - linearEnergy C v + 28*ε*b*Mixed.volume (a/2)*K := by
  have q := recover (D:=deltaAt (actionAt P n β A G) u v) (diff_ray old u v)
    (J:=28*ε*b*Mixed.volume (a/2)*K) (by
      intro t ht sm
      rw [← z.combined hu hv ht sm]
      exact c.total ha hb he ht sm hk g)
  simpa only [deltaAt,one_smul] using q

#print axioms ray
#print axioms Reads.bound

end Higher

end YMCS.Level.PureGuard
