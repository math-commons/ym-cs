import GreenCriterion
/-! The order zero and regularity parts of the inverse test follow
from the solved quadratic history. No uniform inversion disk is used. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation
open YMCS.Pointwise
variable {b r U V X : ℝ} {d : Prop}
variable {R G : ℝ}

open Real
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
include old ht

lemma high_regular : ContDiffAt ℝ ω (highOp B) 0 := by
  have g : ContDiffAt ℝ ω (atStationary B) 0 :=
    (assemble M).contDiff.contDiffAt.prodMk (regular_path B old ht)
  apply ContDiffAt.comp _ _ g
  rw [station_zero]
  exact regular_high (regular_energy old)

lemma inverse_regular : ContDiffAt ℝ ω (susceptibility B) 0 := by
  have u := nonsingular_zero B old ht
  have h : AnalyticAt ℝ Ring.inverse (highOp B 0) := analyticAt_inverse u.unit
  exact (h.comp (high_regular B old ht).analyticAt).contDiffAt

lemma entry_regular (i j : Slot l M) : ContDiffAt ℝ ω (inverseEntry B i j) 0 := by
  exact (project i).contDiff.contDiffAt.comp _
    ((ContinuousLinearMap.apply ℝ (Space2 l M) (Slice.pulse j.1 j.2)).contDiff.contDiffAt.comp _
      (inverse_regular B old ht))

lemma inverse_zero (a : Inverses l τ r G) (i j : Slot l M) :
    ‖inverseEntry B i j 0‖ ≤ G * exp (-r * dist (loc i) (loc j)) := by
  obtain ⟨H,m⟩ := a old B
  rw [inverseEntry,green_zero B old ht H,Real.norm_eq_abs,neg_mul,exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _),mul_comm]
  exact (single_le_sum (f := fun k => exp (r * dist (loc i) (loc (k,j.2))) *
    |basis H i (k,j.2)|) (fun _ _ => by positivity) (mem_univ j.1)).trans
      (signed_test H m i j.2)

omit old ht in
def ChangeGreen (d : Prop) (B : Branch l M β τ A) (r G : ℝ) :=
  ∀ i j, (∀ c, ‖YMCS.Pointwise.slope (inverseEntry B i j) (unit c) 0‖ ≤
    G * exp (-r * dist (loc i) (loc j))) ∧
  (d → ∀ c e, ‖YMCS.Pointwise.slope (YMCS.Pointwise.slope (inverseEntry B i j) (unit e))
    (unit c) 0‖ ≤ G * exp (-r * dist (loc i) (loc j)))

omit old ht in
def VacuumTest (d : Prop) (l : ℕ+) (τ : ℝ) :=
  ∃ r G : ℝ, 0 < r ∧ 0 ≤ G ∧
    ∀ {m : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ m (fine l M) β C F → ∀ B : Branch l M β τ F,
    Solved τ M (β/l.val) (Schur.step l M τ C) B.output → ChangeGreen d B r G

omit old in
theorem green_test (h : VacuumTest d l τ) : GreenTest d l τ := by
  obtain ⟨r,G,hr,hg,a⟩ := h
  obtain ⟨s,K,hs,hk,b⟩ := common_inverse l ht
  refine ⟨min r s,max G K,lt_min hr hs,hg.trans (le_max_left _ _),?_⟩
  intro n M β C A H B ok i j
  have w {p t V W : ℝ} (k : 0 ≤ V) (l : V ≤ W) (e : t ≤ p) :
      V*exp (-p * dist (loc i) (loc j)) ≤ W*exp (-t * dist (loc i) (loc j)) :=
    mul_le_mul l (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg e) dist_nonneg))
      (exp_pos _).le (k.trans l)
  have f := w hg (le_max_left G K) (min_le_left r s)
  have g := a H B ok i j
  exact ⟨entry_regular B (Inputs.solved H) ht i j,(inverse_zero B (Inputs.solved H) ht b i j).trans
    (w hk (le_max_right _ _) (min_le_right _ _)),fun c => (g.1 c).trans f,
    fun h c e => (g.2 h c e).trans f⟩

omit old in
theorem vacuum_cubic (hl : 2 ≤ l.val) (h : VacuumTest False l τ) :
    Uniform l τ 3 := via_first hl ht (green_test ht h)

omit old in
theorem vacuum_jets (hl : 2 ≤ l.val) (h : VacuumTest True l τ) :
    Uniform l τ 3 ∧ Uniform l τ 4 := via_second hl ht (green_test ht h)

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
