import LiftPeriod
import LiftTorus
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

variable {u : AngleBox G p.c}

lemma expanding (q : 0 < σ) (T₀ F ε : ℝ) (h : 0 < ε) :
    ∃ T, T₀ ≤ T ∧ F ≤ exp (σ*T/2) ∧ 2*exp (-(σ*T)) < ε := by
  have d : Tendsto (fun T : ℝ => -(σ*T)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop q)
  have e : Tendsto (fun T : ℝ => 2*exp (-(σ*T))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp d).const_mul 2
  have b : Tendsto (fun T : ℝ => exp (σ*T/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop q).atTop_div_const (by norm_num))
  exact ((eventually_ge_atTop T₀).and
    ((b.eventually (eventually_ge_atTop F)).and (e.eventually (gt_mem_nhds h)))).exists

variable {Y : ∀ i : ℕ, Laws (expand G i)}

lemma ComplexWindow.cauchy (w : ComplexWindow p γ D σ T₀) (r : Along p (p.dataAt γ D))
    (q : 0 < σ) (f : p.B ≤ F) (b : ∀ i, ReadAt p γ D (expand G i) F n (Y i)) :
    CauchySeq (fun i => perLog p (Y i) (pulledBox (expands G i) u)) := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε e
  obtain ⟨T,x,y,z⟩ := expanding q T₀ F _ (half_pos e)
  obtain ⟨j,k⟩ := eventually_atTop.mp (large_expands G T)
  refine ⟨j,?_⟩
  intro i l m h
  rw [dist_eq_norm]
  exact (w.join r f x x y y (k i l) (k m h) (b i) (b m)
    (periodic_match (expands G i) (expands G m) u)).trans_lt (by linarith)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
