import CrossRows

/-!
# Reduction to two ordinary positive integrals

Each cost may be controlled independently. For a given tolerance the
tilt strength must be fixed before taking the small-spacing limit.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}
variable {n m d : ℕ} {X : Samples n} {S : Finset (Fin n)}
variable {x : Marks w n} {ρ σ : ℝ} {k : ℤ} {j : Axis} {p : Label}
variable {v R : α → ℝ} {δ : ℝ} {q : ℕ}
variable {G : (α → Mesh 1) → Prop}

open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist

variable {o : Mesh 1} {b t ε : ℝ}

def rowArea (o : Mesh 1) := rowCount o (lineLength o)
def rowSource (b t : ℝ) (o : Mesh 1) := sourceBill o (evenTick (lineLength o)) b t
def rowCost (k : ℤ) (b : ℝ) (o : Mesh 1) :=
  centerCost k o (evenTick (lineLength o)) b

lemma row_count_pos (o : Mesh 1) {l : ℕ} (d : 0 < l) : 0 < rowCount o l := by
  have := (o.sides 0).pos
  have := (o.sides 1).pos
  unfold rowCount
  positivity

lemma ratio_bill_nonneg (k : ℤ) (o : Mesh 1) : 0 ≤ ratioBill k o := by
  unfold ratioBill partitionRatioSq
  apply div_nonneg _ (sq_nonneg _)
  apply mul_nonneg _ (Conditional.norm_pos _ _).le
  exact integral_nonneg fun U => mul_nonneg (gauge_pos _ _).le (sq_nonneg _)

theorem rows_small (h : 4 ≤ (o.sides 0).val) (u : 0 < lineLength o) (a : 0 < t)
    (r : ratioBill k o ≤ Real.exp (t * rowArea o * ε))
    (s : rowSource b t o ≤ Real.exp (t * rowArea o * ε)) :
    rowCost k b o ≤ ε := by
  have y := (row_bill k h (evenTick (lineLength o)) b t).trans
    ((mul_le_mul_of_nonneg_left s (ratio_bill_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_right r (Real.exp_pos _).le))
  rw [← Real.exp_add,Real.exp_le_exp] at y
  have d : 0 < rowArea o := row_count_pos o u
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*t*rowArea o)
  unfold rowArea rowCost at *
  linarith

lemma side_grows (h : L ∈ sizes) (a : Tendsto w H (approach thermalNode L))
    (i : Axis) : Tendsto (fun u => ((w u).sides i).val) H atTop := by
  have c := tendsto_pi_nhds.mp (tendsto_comap_iff.mp a).snd_nhds i
  refine tendsto_atTop.2 fun n => ?_
  have z := ((spacing L).comp a).mul_const (n:ℝ)
  rw [zero_mul] at z
  filter_upwards [z.eventually_lt c (h i)] with u y
  have t : (w u).a * (n:ℝ) < (w u).a * (((w u).sides i).val:ℝ) := y
  exact_mod_cast (lt_of_mul_lt_mul_left t (w u).pos.le).le

lemma rows_fit (h : L ∈ sizes) (a : Tendsto w H (approach thermalNode L)) :
    ∀ᶠ u in H, 4 ≤ ((w u).sides 0).val ∧ 0 < lineLength (w u) := by
  filter_upwards [(side_grows h a 0).eventually (eventually_ge_atTop 4),
    (side_grows h a 2).eventually (eventually_ge_atTop 16)] with u g j
  exact ⟨g,by unfold lineLength middle; omega⟩

def SmallSources (k : ℤ) (b : ℝ) (H : Filter α) (w : α → Mesh 1) :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ᶠ u in H,
    ratioBill k (w u) ≤ Real.exp (t * rowArea (w u) * ε) ∧
    rowSource b t (w u) ≤ Real.exp (t * rowArea (w u) * ε)

theorem row_cost_limit (h : L ∈ sizes) (a : Tendsto w H (approach thermalNode L))
    (z : SmallSources k b H w) :
    Tendsto (fun u => rowCost k b (w u)) H (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε g
  obtain ⟨t,d,v⟩ := z (ε/2) (by positivity)
  filter_upwards [v,rows_fit h a] with u i m
  have l : 0 ≤ rowCost k b (w u) := (abs_nonneg _).trans
    (center_cost_lower k m.1 m.2 _ b)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg l]
  exact (rows_small m.1 m.2 d i.1 i.2).trans_lt (by linarith)

theorem actual_mean_limit (h : L ∈ sizes) (a : Tendsto w H (approach thermalNode L))
    (z : SmallSources k b H w) :
    Tendsto (fun u => columnCenter k (w u)) H (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε g
  filter_upwards [rows_fit h a,(row_cost_limit h a z).eventually (gt_mem_nhds g)] with u m t
  rw [Real.dist_eq]
  exact (center_cost_lower k m.1 m.2 _ b).trans_lt t

theorem deviation_limit (h : L ∈ sizes) (a : Tendsto w H (approach thermalNode L))
    (z : SmallSources k b H w) :
    Tendsto (fun u => lineDeviation k (w u)) H (𝓝 0) := by
  have t := (row_cost_limit h a z).const_mul 2
  rw [mul_zero] at t
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards [rows_fit h a] with u m
    exact absolute_nonneg k m.1 _
  filter_upwards [rows_fit h a] with u m
  exact center_cost_upper k m.1 m.2 _ b

def SourceTest (k : ℤ) (b : ℝ) (H : Filter α) (v : α → ℝ) :=
  ∀ {w : α → Mesh 1} {L : Period}, AtSpacing v w → L ∈ sizes →
    Tendsto w H (approach thermalNode L) → SmallSources k b H w

theorem collapse_of_sources (a : SourceTest k b H v) : Collapse k H v := by
  apply collapse_of_absolute
  intro w f L h g
  refine (Eventually.of_forall fun q r => ?_).frequently
  exact deviation_limit (shorter_pos h r) (shorter h r g)
    (a (fun u => f u) (shorter_pos h r) (shorter h r g))

end YMCS.Marked.XJ.Match.Cross.Gram.Board
