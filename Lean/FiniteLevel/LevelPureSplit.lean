import LevelPureCompare
/-!
# Split rejection and exterior mass without charging a bad input twice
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
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

theorem split_cost (g : Screen l M) (k : Regular g r)
    {S : Set (Noise.Joint l M)} (m : MeasurableSet S)
    (left : g.accept ⊆ S) (right : S ⊆ g.cap)
    (I : Laws (fine l M)) (h : 0 ≤ t) :
    ‖asDensity (I.out (gate (cap_meas g k.mid)) h) - asDensity (I.out (gate m) h)‖ +
    ‖asDensity (I.out (gate m) h) - asDensity (I.out (gate k.branch) h)‖ ≤
      (∫ U, g.peak I.a U ∂prior (fine l M)) + (Noise.law M t).real g.fail * I.mass := by
  obtain ⟨e,f⟩ := k.both I t
  have d : Integrable (S.indicator (YMCS.Contour.Guard.base I.a))
      ((prior (fine l M)).prod (Noise.law M t)) :=
    (I.ia.comp_fst _).indicator m
  have x := (pair I (cap_meas g k.mid) m h).pays e d (e.sub d).norm (fun _ => le_rfl)
  have y := (pair I m k.branch h).pays d f (d.sub f).norm (fun _ => le_rfl)
  refine (add_le_add x y).trans ?_
  rw [← integral_add (e.sub d).norm (d.sub f).norm,Laws.mass,
    ← g.payment I.a k.bad I.ia (k.peak I) (k.charge I t)]
  refine integral_mono ((e.sub d).norm.add (d.sub f).norm) (k.charge I t) fun z => ?_
  simp only [Pi.sub_apply]
  by_cases v : z ∈ S
  · simpa only [Set.indicator_of_mem v,Set.indicator_of_mem (right v),sub_self,
      norm_zero,zero_add] using g.symmetric I.a z
  have a : z ∉ g.accept := fun u => v (left u)
  simpa only [Set.indicator_of_notMem v,Set.indicator_of_notMem a,sub_self,
    norm_zero,add_zero] using g.symmetric I.a z

#print axioms split_cost

end YMCS.Level.PureGuard
