import TwinGap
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

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

lemma pay_ratio (p₀ : 0 < F) (h : J.a 1 ≠ 0) :
    ‖removed l k F n J‖ * (a*J.mass/‖J.a 1‖) =
      a * relativeMass l k M F n J.mass := by
  have v := norm_ne_zero_iff.mpr h
  have t : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖(source l k M F n).trace‖ :=
    (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k _).symm
  rw [relativeMass,t,removed,norm_div]
  have z := (source_pos l k M p₀ n).ne'
  field_simp

lemma root_restore (h : Anchor p J (anchoredLog p J))
    (v : Anchor p J' (anchoredLog p J')) (i : ReadAt p γ D N F n J')
    (m : SectionOn p M) (p₀ : 0 < F) (t : 0 ≤ a) (b : a ≤ 1/2)
    (r : Nearest p J (halfValue p s J') a)
    (w : ‖1 - removed l k F n J*reducedZ p J‖ ≤ x)
    (c : relativeMass l k M F n J.mass ≤ y) :
    Agrees p (halfValue p s J') ∧ Integrable (glue p (halfValue p s J')) (prior M) ∧
      ‖1 - removed l k F n J*rootZ p s J'‖ ≤ x+a*y := by
  obtain ⟨g,u⟩ := r.integral m t (half_measurable v i r b m)
  refine ⟨half_agrees v i r b,g,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub 1 (removed l k F n J*reducedZ p J) _).trans
    (add_le_add w ?_)
  rw [← mul_sub,norm_mul,norm_sub_rev]
  apply le_trans (mul_le_mul_of_nonneg_left u (norm_nonneg _))
  rw [pay_ratio p₀ h.2.2.1]
  exact mul_le_mul_of_nonneg_left c t

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
