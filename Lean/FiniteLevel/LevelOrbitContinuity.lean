import LevelOrbitPrice
/-!
# Continuous angular series and a measurable extension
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
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
variable {F : Field M → ℝ} {I : Laws M} {g : Frames M} {q d : ℝ}
lemma cont_chart (ht : 0 < t) (hk : 0 ≤ K) (hy : 0 < ρ) (p : pays ht.le K G) :
    ContinuousOn (chartSum ρ G) {v | ‖v‖ ≤ ρ/2} := by
  let L := (univ : Finset (Site M × Axis))
  have e := Mixed.volume_nonneg ht
  let C : NNReal := ⟨2/ρ * (L.card * Mixed.volume t) * K, by positivity⟩
  suffices LipschitzOnWith C (chartSum ρ G) {v | ‖v‖ ≤ ρ/2} from this.continuousOn
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro u hu v hv
  refine (chart_bound ht hk hy p (ε:=‖u-v‖/ρ) (by positivity) hu hv
    (by rw [div_mul_cancel₀ _ hy.ne']) (L:=L) (fun i hi => (hi (mem_univ _)).elim)).trans_eq ?_
  change _ = 2/ρ * (L.card * Mixed.volume t) * K * ‖u-v‖
  ring

def readAt (G : Dens M) (ρ d : ℝ) :=
  {U : Field M | Small d U}.piecewise
    (fun U => (chartSum ρ G (Vacuum.coord U)).im) (fun _ => 0)

lemma read_eq (G : Dens M) (ρ : ℝ) (h : Small d U) :
    readAt G ρ d U = (chartSum ρ G (Vacuum.coord U)).im :=
  Set.piecewise_eq_of_mem _ _ _ (show U ∈ {T | Small d T} from h)

def Domain (d h : ℝ) :=
  ∀ {M : Shape} {U : Field M}, Small d U →
    ‖Vacuum.coord U‖ ≤ h ∧ lift (Vacuum.coord U) = U ∧ ContinuousAt Vacuum.coord U

theorem readable (ht : 0 < t) (hk : 0 ≤ K) (hy : 0 < ρ) (p : pays ht.le K G)
    (z : Domain d h) (hd : 0 < d) (low : h ≤ ρ/2) :
    Measurable (readAt G ρ d) ∧ ContinuousOn (readAt G ρ d) {U | Small d U} := by
  have c : ContinuousOn Vacuum.coord {U : Field M | Small d U} :=
    fun _ a₀ => (z a₀).2.2.continuousWithinAt
  have j : ContinuousOn (fun U : Field M => (chartSum ρ G (Vacuum.coord U)).im)
      {U | Small d U} :=
    Complex.continuous_im.comp_continuousOn ((cont_chart ht hk hy p).comp c
      (fun _ x₀ => (z x₀).1.trans low))
  have m : MeasurableSet {U : Field M | Small d U} := by
    simp only [small_iff hd]
    exact measurableSet_lt (measurable_id.dist measurable_const) measurable_const
  exact ⟨j.measurable_piecewise continuous_const.continuousOn m,
    j.congr (fun _ h => read_eq G ρ h)⟩

#print axioms cont_chart
#print axioms readable

end Orbit

end YMCS.Level.PureGuard
