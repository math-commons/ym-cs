import DepthThird
import EnergySlots

/-! The outgoing cubic term has a common mismatch contribution.
In the limit it cancels between the two sequences. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}
open YMCS.Variation Mixed.Susceptibility
open Continuation

lemma app_limit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → E →L[ℝ] F} {g : E →L[ℝ] F}
    {a : ℕ → E} {b : E} (h : Tendsto f atTop (𝓝 g)) (u : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun i => f i (a i)) atTop (𝓝 (g b)) := by
  have c : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (c.tendsto _).comp (h.prodMk_nhds u)

def Transition.sel (s : Transition l τ M) : SelectedStep l τ :=
  ⟨M,s.old.n,s.old.β,s.old.C,s.old.F,s.old.live,s.B⟩

def Transition.col (s : Transition l τ M) (e : AngleSlot M) :=
  tangent s.B (unit e)

def limitCol (l : ℕ+) (τ : ℝ) (e : AngleSlot M) : JointPoint l M :=
  (assemble M (unit e),limitResponse l τ (assemble M (unit e)))

def Transition.raw (s : Transition l τ M) (e : AngleSlot M) :=
  fineInput l M (s.col e)

def limitRaw (l : ℕ+) (τ : ℝ) (e : AngleSlot M) :=
  fineInput l M (limitCol l τ e)

variable {x : ℕ → Transition l τ M}

lemma col_limit (hl : 2 ≤ l.val) (ht : 0 < τ)
    (g : Tendsto (fun i => (x i).old.n) atTop atTop) (e : AngleSlot M) :
    Tendsto (fun i => (x i).col e) atTop (𝓝 (limitCol l τ e)) :=
  tendsto_const_nhds.prodMk_nhds (response_limit hl ht g (fun i => (x i).old.live)
    (fun i => (x i).B) (assemble M (unit e)))

lemma raw_limit (hl : 2 ≤ l.val) (ht : 0 < τ)
    (g : Tendsto (fun i => (x i).old.n) atTop atTop) (e : AngleSlot M) :
    Tendsto (fun i => (x i).raw e) atTop (𝓝 (limitRaw l τ e)) :=
  ((fineInput l M).continuous.tendsto _).comp (col_limit hl ht g e)

def mismatch3 (a b c : JointPoint l M) :=
  ∑ e : Site M × Axis, D₃ (Susceptibility.cost l e) 0 a b c

lemma Transition.out3 (ht : 0 < τ) (s : Transition l τ M) (a : AngleSlot M) (v : ListOf M 2) :
    s.next.jet 2 a v =
      (l.val:ℝ) * tri (s.old.jet 2) (s.raw a) (s.raw (v 0)) (s.raw (v 1)) +
      τ⁻¹ * mismatch3 (s.col a) (s.col (v 0)) (s.col (v 1)) := by
  have h : s.next.jet 2 a v =
      D₃ s.sel.nextValue 0 (unit a) (unit (v 0)) (unit (v 1)) := by
    simp only [HistoryAt.jet,coeff,Mixed.derivative,iteratedFDeriv_succ_apply_right]
    rfl
  rw [h,← s.old.third]
  exact (at_cubic s.B (Inputs.solved s.old.live) ht (unit a) (unit (v 0)) (unit (v 1))).trans
    (split_three s.sel (s.col a) (s.col (v 0)) (s.col (v 1)))

lemma out_limit3 (hl : 2 ≤ l.val) (ht : 0 < τ)
    {T : Tensor M 2} {U : Tensor (fine l M) 2}
    (t : Arrives (fun i => (x i).next) T) (u : Arrives (fun i => (x i).old) U)
    (a : AngleSlot M) (v : ListOf M 2) :
    T a v =
      (l.val:ℝ) * tri U (limitRaw l τ a) (limitRaw l τ (v 0)) (limitRaw l τ (v 1)) +
      τ⁻¹ * mismatch3 (limitCol l τ a) (limitCol l τ (v 0)) (limitCol l τ (v 1)) := by
  have f := col_limit (x := x) hl ht u.1
  have r := raw_limit (x := x) hl ht u.1
  have m : Tendsto (fun i => mismatch3 ((x i).col a) ((x i).col (v 0)) ((x i).col (v 1)))
      atTop (𝓝 (mismatch3 (limitCol l τ a) (limitCol l τ (v 0)) (limitCol l τ (v 1)))) := by
    unfold mismatch3
    refine tendsto_finsetSum _ fun e _ => ?_
    exact app_limit (app_limit (app_limit (tendsto_const_nhds
      (x := D₃ (Susceptibility.cost l e) 0)) (f a)) (f (v 0))) (f (v 1))
  have w := ((tri_limit u.2 (r a) (r (v 0)) (r (v 1))).const_mul (l.val:ℝ)).add
    (m.const_mul τ⁻¹)
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t.2 a) v)
    (w.congr fun i => ((x i).out3 ht a v).symm)

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
