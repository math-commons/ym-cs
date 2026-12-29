import CompactAttachment

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (p : 0 < ρ) (a : 0 < η) (hb : 0 < β)
    (model : TrialIdentity B P U ρ η) (linkage : LocalScore W P)


theorem solved_real {N : Expansion l M} (hu : Box u) (hx : Box x)
    (f : ∀ i, evaluateReal (N i) (argument u x) = (x i:ℂ)) :
    Solves 0 N (half M) (unitPoint u hu) (fun i => x i) := by
  intro i
  have c : Sum.elim (fun j => (x j:ℂ)) (readRows (unitPoint u hu) (half M)) =
      fun j => (argument u x j:ℂ) := by
    funext j
    rcases j with j|j
    · rfl
    exact half_reads u hu j
  have y := f i
  rw [eval_eq _ _ (box_arg u x hu hx)] at y
  rw [Pi.zero_apply,map_zero,zero_add,c]
  exact y.symm

theorem compare_real {N : Expansion l M}
    (c : Rows loc (marks l M) hr (1/8) N) (y : Rows loc (rawMark l M) hr (1/2) Y)
    (k : ClassicalTail.Stationary N (half M) Y)
    (hu : Box u) (hx : ∀ i, |x i| ≤ 1/2)
    (f : ∀ i, evaluateReal (N i) (argument u x) = (x i:ℂ)) :
    ∀ i, evaluate (unitPoint u hu) (Y i) = (x i:ℂ) := by
  have s : ImplicitRows.Small loc (rawMark l M) hr 0 N (half M) :=
    ⟨fun i => by rw [Pi.zero_apply,zeroCost]; norm_num,c,half_bound hr l M⟩
  have z : ImplicitRows.step 0 N (half M) Y = Y := by
    funext i; simpa [ImplicitRows.step] using (k i).symm
  have t := solve_read s y z (unitPoint u hu)
  have d : Box x := fun i => (hx i).trans (by norm_num)
  exact congrFun (ImplicitRows.unique s _ (small_read y _)
    (fun i => by simpa using hx i) t (solved_real u x hu d f))

include p a hb model linkage
theorem describes (c : Rows loc (marks l M) hr (1/8) (P.force + extra W P.coefficient U))
    (y : Rows loc (rawMark l M) hr (1/2) Y)
    (k : ClassicalTail.Stationary (P.force + extra W P.coefficient U) (half M) Y) :
    Describes ρ (β/l.val) B.output (result P U Y) := by
  have q := (tendsto_id (x := 𝓝 (0:AngleSlot M → ℝ))).prodMk_nhds (approaching B ρ η)
  have m : ∀ᶠ x : Slot l M → ℝ in 𝓝 0, ∀ i, |x i| ≤ 1/2 := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).tendsto _).abs.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [boxes,(approaching B ρ η).eventually m,q.eventually linkage,
    trial_min B P U p a model hb,recover B P U p a model] with v hv hx hy g e
  have f := full_equation W P U v (displacement B ρ η v) hv
    (fun i => (hx i).trans (by norm_num)) hy g
  have z := compare_real hr v _ Y c y k hv hx f
  exact (read_result P U v _ Y hv (fun i => (hx i).trans (by norm_num))
    (fun i => (row_norm _ _ _ _ y i).trans (by norm_num)) z).trans e

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
