import RectSaving
import RectNormalize
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}


/-- Replace the auxiliary normalization of the discarded mass by the
original positive Wilson trace. -/
lemma Saving.original_error (s : Saving p D d (count M/F^3) F A u) {x y : ℝ}
    (f : 0 < F)
    (e : discrepancy (source l k M F n) x ≤
      A*(count M/F^3) + 15*p.transport*(count M/F^3)*F)
    (q : y ≤ (exp x*(source l k M F n).reference) * exp (u.cap F)) :
    relativeMass l k M F n y ≤ exp (-(d/8*F)) := by
  have b : 0 < (source l k M F n).reference :=
    Laws.reference_pos (Laws.actual_positive _ _ _)
  have z := source_pos l k M f n
  have t : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖(source l k M F n).trace‖ :=
    (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k _).symm
  rw [relativeMass,t]
  have a := mul_pos (exp_pos x) b
  refine (two_ratios a z ?_ ((div_le_iff₀' a).mpr q)).trans (exp_le_exp.mpr s.margin)
  rw [log_div a.ne' z.ne',log_mul (exp_pos _).ne' b.ne',log_exp]
  exact e

lemma Saving.original_mass (s : Saving p D d (count M/F^3) F A u) {x y : ℝ}
    (f : 0 < F)
    (e : discrepancy (source l k M F n) x ≤
      A*(count M/F^3) + 15*p.transport*(count M/F^3)*F)
    (q : y / (exp x*(source l k M F n).reference) ≤ exp (u.K + u.L*u.v*F)) :
    relativeMass l k M F n y ≤
      exp (p.base + A*(count M/F^3) + p.rate D*(count M/F^3)*F) := by
  have b : 0 < (source l k M F n).reference :=
    Laws.reference_pos (Laws.actual_positive _ _ _)
  have z := source_pos l k M f n
  have t : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖(source l k M F n).trace‖ :=
    (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k _).symm
  rw [relativeMass,t]
  have a := mul_pos (exp_pos x) b
  rw [s.volume,s.mass] at q
  refine (two_ratios a z (P := discrepancy (source l k M F n) x) ?_ q).trans
    (exp_le_exp.mpr ?_)
  · rw [log_div a.ne' z.ne',log_mul (exp_pos _).ne' b.ne',log_exp]
    exact le_rfl
  unfold Setup.rate
  linarith only [e]

theorem Saving.probes {S : Shape} {I J : Laws S}
    (s : Saving p D d (count M/F^3) F A u)
    (tr : I.trace = Z (inputGrid l n M) (F*l.val^n) k)
    (e : relativeMass l k M F n (I.sub J).mass ≤ exp (-(d/8*F)))
    (c : relativeMass l k M F n J.mass ≤
      exp (p.base + A*(count M/F^3) + p.rate D*(count M/F^3)*F)) :
    I.Accurate J (d/32*F) := by
  have y := s.room.1
  have p₀ : 0 < ‖I.trace‖ := by
    rw [tr]
    exact source_pos l k M y n
  have t : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖I.trace‖ := by
    rw [tr]
    exact (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k _).symm
  rw [relativeMass,t] at e c
  apply Laws.accurate s.min_size p₀
  · rwa [show 4*(d/32*F) = d/8*F by ring]
  rw [show 2*(d/32*F) = d/16*F by ring]
  exact c.trans (exp_le_exp.mpr s.normalized)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
