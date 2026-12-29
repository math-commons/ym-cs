import TrialContact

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


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

variable (ht : 0 < τ)

structure TrialCost (l : ℕ+) (M : Shape) where
  value : Joint l M
  linear : Lift l M
  angled : Lift l M
  η : ℝ

namespace TrialCost
variable (T : TrialCost l M)

def whole : TrialSeries l M := ⟨0,0,T.value,T.linear,T.angled,T.η⟩

def parts : TrialSeries l M where
  low := piece T.value (coarseAxis l M)
  quad := piece T.value (freeAxis l M)
  rest y := fromDegree 3 (T.value y)
  linear := T.linear
  angled := T.angled
  η := T.η

structure Prices (D : ℝ) (h : 0 < r) (R D₀ δ : ℝ) : Prop where
  positive : 1 ≤ R
  value : jointPays (add_nonneg h.le h.le) R T.value
  linear : accepts h.le (δ/2) T.linear
  exact_linear : ∀ i, degreePart 1 (T.linear i) = T.linear i
  angles : accepts h.le R T.angled
  higher : ∀ i, Starts 2 (T.angled i)
  bound : 0 < δ ∧ δ ≤ 1 ∧ loss l r δ ≤ 1/4
  multiplier : factor l r T.whole.pack.coefficient D ≤ D₀

theorem check_price (p : T.Prices D h R D₀ δ) :
    Bounds T.parts.pack T.linear D h R D₀ δ := by
  exact ⟨p.positive,coarse_price h.le T.value p.value,fun _ => exact_degree (Jet.pure _ _),
    piece_price h.le T.value loc (free_axis h.le) p.value,fun _ => Jet.pure _ _,
    fun i => (select_bound _ (3 ≤ ·) _).trans (p.value i),fun i => order_cut _ 3,
    p.linear,p.exact_linear,p.angles,p.higher,p.bound,p.multiplier⟩

lemma whole_eval (hu : Box u) (hx : Box x) :
    lowAt T.whole.pack u x = SeriesGradient.total T.value (argument u x) := by
  have f : fromDegree 2 (0:Series (Slot l M)) = 0 := by
    apply same
    intro m
    have e : entry m (0:Series (Slot l M)) = 0 := map_zero (projection m)
    simp [fromDegree,select_entry,e]
  simp only [lowAt,whole,TrialSeries.pack,Pi.zero_apply,f,eval_eq _ _ hu,eval_eq _ _ hx,
    map_zero,sum_const_zero,zero_add]

def Limit (B : Branch l M β τ A) (C : Schur.Cov (fine l M)) (b : ℝ) :=
  ∀ u x, Box u → Box x →
    Tendsto (fun t : ℝ => SeriesGradient.total T.value (t • argument u x)/(t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (leading B C b T.η u x : ℂ))

include old s e in
theorem identify (f : T.Prices D h R D₀ δ) (k : R*ρ ≤ δ/2)
    (j : JetOf b β A J) (g : Physical B T.whole.pack T.linear b T.η J)
    (v : Describes (ρ*b) β A G) : T.Limit B C b := by
  have q : accepts h.le δ (adjusted T.whole.pack T.linear ρ).angled := fun i =>
    (addCost _ _ _).trans ((add_le_add (f.linear i)
      (AnalyticHistory.residual_bound s e _ _ (f.angles i))).trans (by linarith))
  have m := physical_scale B T.whole.pack G T.linear s e j g f.exact_linear f.higher v
  have y := trial_from_input B _ G old v m
    (fun i => (row_norm _ _ _ _ q i).trans f.bound.2.1)
  have a := inherited_order B _ G m
  intro u x hu hx
  have r₁ := trial_error B _ _ u x hu hx y (fun i => (a i).smaller (by norm_num))
  have z := (leading_limit B u x old (b := b) (η := T.η)).sub
    (undo_scale B T.whole.pack u x T.linear s e r₁)
  rw [sub_zero] at z
  refine z.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((line_tends u).eventually boxes),
    mem_nhdsWithin_of_mem_nhds ((line_tends x).eventually boxes)] with t w₁ w₂
  rw [whole_eval _ _ T w₁ w₂,argument_scale,← sub_div,sub_sub_cancel]

end TrialCost
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
