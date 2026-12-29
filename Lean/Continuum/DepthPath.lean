import DepthLarge
import DepthStation

/-! Read any vertical displacement by the actual inverse Hessian.
In particular this applies to each higher derivative of the graph. -/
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
open YMCS.Stationary YMCS.Stationary.Reduced Assembly.Moving
open YMCS.Variation.Depth

abbrev Transition.path (s : Transition l τ M) := atStationary s.B

theorem Transition.critical (ht : 0 < τ) (s : Transition l τ M) :
    Critical s.sel.jointEnergy s.path (ContinuousLinearMap.fst ℝ _ _) (assemble M) :=
  critical_path s.B (Inputs.solved s.old.live) ht

lemma Transition.read_vertical (ht : 0 < τ) (s : Transition l τ M)
    (a : JointPoint l M) (e : a.1 = 0) (i : Slot l M) :
    a.2 i.1 i.2 = ∑ j : Slot l M, s.green i j * D₂ s.sel.jointEnergy 0 a (highPulse j) := by
  let w := highOp s.B 0 a.2
  have h : susceptibility s.B 0 w = a.2 :=
    solve_of_unit (nonsingular_zero s.B (Inputs.solved s.old.live) ht) rfl
  refine (congrArg (fun u : Space2 l M => u i.1 i.2) h.symm).trans ?_
  refine (apply_op i (susceptibility s.B 0).toLinearMap w).trans ?_
  refine sum_congr rfl fun j _ => congrArg (s.green i j * ·) ?_
  change highOp s.B 0 a.2 j.1 j.2 = _
  rw [← test_axis (highOp s.B 0 a.2) j,highOp,station_zero]
  change inner ℝ (D₁ (Reduced.gradient (energy l M s.old.β τ s.old.F)) 0 (0,a.2)) _ = _
  rw [inner_eq (regular_energy (Inputs.solved s.old.live)),← e,Prod.mk.eta,e]
  rfl

lemma Transition.split (s : Transition l τ M) (v : Fin p → JointPoint l M) :
    dAt p s.sel.jointEnergy v =
    (l.val:ℝ) * s.old.form p (fun j => fineInput l M (v j)) +
    τ⁻¹ * ∑ e : Site M × Axis, dAt p (Susceptibility.cost l e) v :=
  energy_derivative (Inputs.solved s.old.live) v

variable {x y : ℕ → Transition l τ M}

lemma joint_below
    (h : Below p (fun i => (x i).old.action) (fun i => (y i).old.action)) :
    Below (E := JointPoint l M) (F := ℝ) p (fun i => (x i).sel.jointEnergy) (fun i => (y i).sel.jointEnergy) := by
  intro k hk v
  obtain ⟨a,b,c⟩ := h k hk (fun j => fineInput l M (v j))
  let d := τ⁻¹ * ∑ e : Site M × Axis, dAt k (Susceptibility.cost l e) v
  exact ⟨_,((b.const_mul (l.val:ℝ)).add_const d).congr (fun i => ((x i).split v).symm),
    ((c.const_mul (l.val:ℝ)).add_const d).congr (fun i => ((y i).split v).symm)⟩

def Grows (x : ℕ → Transition l τ M) := Tendsto (fun i => (x i).old.n) atTop atTop

lemma tangent_limit (hl : 2 ≤ l.val) (ht : 0 < τ) (hx : Grows x) (v : Vars M) :
    Tendsto (fun i => D₁ (x i).path 0 v) atTop
      (𝓝 (assemble M v,limitResponse l τ (assemble M v))) := by
  have k := response_limit hl ht hx (fun i => (x i).old.live) (fun i => (x i).B) (assemble M v)
  refine (tendsto_const_nhds.prodMk_nhds k).congr fun i => ?_
  exact (tangent_eq (x i).B (Inputs.solved (x i).old.live) ht v).symm

lemma vertical_joint (hl : 2 ≤ l.val) (ht : 0 < τ) (hx : Grows x) (hy : Grows y)
    (a b : ℕ → JointPoint l M) (e : ∀ i, (a i).1 = 0) (f : ∀ i, (b i).1 = 0)
    (u : ∀ j : Slot l M,
      YMCS.Variation.Depth.Joint (fun i => D₂ (x i).sel.jointEnergy 0 (a i) (highPulse j))
        (fun i => D₂ (y i).sel.jointEnergy 0 (b i) (highPulse j))) :
    YMCS.Variation.Depth.Joint a b := by
  choose w r s using u
  let v : Space2 l M := WithLp.toLp 2 (Slice.wave (fun i =>
    ∑ j : Slot l M, limitGreen l τ M i j * w j))
  have t (z : ℕ → Transition l τ M) (g : Grows z)
      (d : ℕ → JointPoint l M) (k : ∀ i, (d i).1 = 0)
      (j : ∀ j : Slot l M, Tendsto (fun i => D₂ (z i).sel.jointEnergy 0 (d i) (highPulse j))
        atTop (𝓝 (w j))) : Tendsto d atTop (𝓝 (0,v)) := by
    have m := green_limit (x := z) hl ht g
    have p (i : Slot l M) : Tendsto (fun n => (d n).2 i.1 i.2) atTop (𝓝 (v i.1 i.2)) := by
      refine (tendsto_finsetSum (univ : Finset (Slot l M)) fun q _ =>
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp m i) q).mul (j q)).congr ?_
      exact fun n => ((z n).read_vertical ht _ (k n) i).symm
    have p' (i : Free l M) : Tendsto (fun n => (d n).2 i) atTop (𝓝 (v i)) :=
      ((PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).tendsto _).comp
        (tendsto_pi_nhds.mpr fun j => p (i,j))
    have r' : Tendsto (fun n => (d n).1) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun i => (k i).symm
    have s' : Tendsto (fun n => (d n).2) atTop (𝓝 v) :=
      ((PiLp.continuous_toLp 2 (fun _ : Free l M => Colour.Triple)).tendsto _).comp
        (tendsto_pi_nhds.mpr p')
    exact r'.prodMk_nhds s'
  exact ⟨_,t x hx a e r,t y hy b f s⟩

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
