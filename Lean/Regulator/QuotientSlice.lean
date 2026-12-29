import QuotientValue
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

variable {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}

variable {z : AngleSlot M → ℂ}

def splitting (z : AngleSlot M → ℂ) (w : ℂ) (j : AngleSlot M) :=
  ((z j).re:ℂ) + w * (z j).im

lemma split_bound (v : ‖z‖ ≤ p.c/6) {w : ℂ} (g : ‖w‖ ≤ 5) (j) :
    ‖splitting z w j‖ ≤ p.c := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have s := (norm_le_pi_norm z j).trans v
  linarith only [(Complex.abs_re_le_norm _).trans s,
    (Complex.abs_im_le_norm _).trans s,mul_le_mul_of_nonneg_right g (abs_nonneg (z j).im)]

lemma split_at_I (z : AngleSlot M → ℂ) : splitting z Complex.I = z := by
  funext j
  rw [splitting,mul_comm,Complex.re_add_im]

lemma split_real (v : ‖z‖ ≤ p.c/6) (w : ℝ) (h : |w| ≤ 4) :
    ∃ u : AngleBox M p.c, splitting z w = fun i => (u.val i:ℂ) := by
  let u := fun i => (z i).re + w*(z i).im
  have e : splitting z w = fun i => (u i:ℂ) := by
    funext i
    simp [u,splitting]
  refine ⟨⟨u,(pi_norm_le_iff_of_nonneg p.room.live.le).mpr ?_⟩,e⟩
  intro j
  have t := split_bound v (w := (w:ℂ)) (by simpa using h.trans (by norm_num)) j
  rwa [e,Complex.norm_real] at t

lemma split_unit (v : ‖z‖ ≤ p.c/6) {w : ℂ} (g : w ∈ Metric.ball (0:ℂ) 5) (j) :
    ‖splitting z w j‖ ≤ 1 :=
  (split_bound v (show ‖w‖ < 5 by simpa using g).le j).trans (smaller p).le

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
