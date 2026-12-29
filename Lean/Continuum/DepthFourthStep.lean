import DepthFourthWard

/-! In the limit the three terms from the second derivative of the
stationary graph and the fourth-order mismatch are common. -/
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

def mismatch4 (a b c d : JointPoint l M) :=
  ∑ e : Site M × Axis, D₄ (Susceptibility.cost l e) 0 a b c d

def recoil (s : Transition l τ M) (a b c d : AngleSlot M) :=
  D₃ s.sel.jointEnergy 0 (s.col a) (s.curve b c) (s.col d) +
  (D₃ s.sel.jointEnergy 0 (s.col b) (s.curve a c) (s.col d) +
   D₃ s.sel.jointEnergy 0 (s.curve a b) (s.col c) (s.col d))

def limitRecoil (l : ℕ+) (τ : ℝ) (G : Tensor (fine l M) 2) (a b c d : AngleSlot M) :=
  joint3 l τ G (limitCol l τ a) (limitBend l τ G b c) (limitCol l τ d) +
  (joint3 l τ G (limitCol l τ b) (limitBend l τ G a c) (limitCol l τ d) +
   joint3 l τ G (limitBend l τ G a b) (limitCol l τ c) (limitCol l τ d))

lemma Transition.out4 (ht : 0 < τ) (s : Transition l τ M) (a : AngleSlot M) (v : ListOf M 3) :
    s.next.jet 3 a v =
      (l.val:ℝ) * quadri (s.old.jet 3) (s.raw a) (s.raw (v 0)) (s.raw (v 1)) (s.raw (v 2)) +
      (τ⁻¹ * mismatch4 (s.col a) (s.col (v 0)) (s.col (v 1)) (s.col (v 2)) +
       recoil s a (v 0) (v 1) (v 2)) := by
  have h : s.next.jet 3 a v =
      D₄ s.sel.nextValue 0 (unit a) (unit (v 0)) (unit (v 1)) (unit (v 2)) := by
    simp only [HistoryAt.jet,coeff,Mixed.derivative,iteratedFDeriv_succ_apply_right]
    rfl
  rw [h,← s.old.fourth,← add_assoc,add_comm]
  unfold recoil
  rw [add_assoc,add_assoc]
  refine (at_quartic s.B (Inputs.solved s.old.live) ht (unit a)
    (unit (v 0)) (unit (v 1)) (unit (v 2))).trans ?_
  apply congrArg (_ + ·)
  apply congrArg (_ + ·)
  apply congrArg (_ + ·)
  exact split_four s.sel (s.col a) (s.col (v 0)) (s.col (v 1)) (s.col (v 2))

variable {x : ℕ → Transition l τ M} {G : Tensor (fine l M) 2}

lemma recoil_limit (hl : 2 ≤ l.val) (ht : 0 < τ)
    (u : Arrives (fun i => (x i).old) G) (a b c d : AngleSlot M) :
    Tendsto (fun i => recoil (x i) a b c d) atTop (𝓝 (limitRecoil l τ G a b c d)) := by
  have f := col_limit (x := x) hl ht u.1
  have z := curve_limit (x := x) hl ht u
  exact (joint3_limit (x := x) u (f a) (z b c) (f d)).add
    ((joint3_limit (x := x) u (f b) (z a c) (f d)).add
     (joint3_limit (x := x) u (z a b) (f c) (f d)))

lemma out_limit4 (hl : 2 ≤ l.val) (ht : 0 < τ) (g : Common l τ G)
    {T : Tensor M 3} {U : Tensor (fine l M) 3}
    (t : Arrives (fun i => (x i).next) T) (u : Arrives (fun i => (x i).old) U)
    (a : AngleSlot M) (v : ListOf M 3) :
    T a v =
      (l.val:ℝ) * quadri U (limitRaw l τ a) (limitRaw l τ (v 0))
        (limitRaw l τ (v 1)) (limitRaw l τ (v 2)) +
      (τ⁻¹ * mismatch4 (limitCol l τ a) (limitCol l τ (v 0))
        (limitCol l τ (v 1)) (limitCol l τ (v 2)) +
       limitRecoil l τ G a (v 0) (v 1) (v 2)) := by
  have f := col_limit (x := x) hl ht u.1
  have r := raw_limit (x := x) hl ht u.1
  have m : Tendsto (fun i => mismatch4 ((x i).col a) ((x i).col (v 0))
      ((x i).col (v 1)) ((x i).col (v 2))) atTop
      (𝓝 (mismatch4 (limitCol l τ a) (limitCol l τ (v 0))
        (limitCol l τ (v 1)) (limitCol l τ (v 2)))) := by
    unfold mismatch4
    refine tendsto_finsetSum _ fun e _ => ?_
    exact app_limit (app_limit (app_limit (app_limit (tendsto_const_nhds
      (x := D₄ (Susceptibility.cost l e) 0)) (f a)) (f (v 0))) (f (v 1))) (f (v 2))
  have w := ((quadri_limit u.2 (r a) (r (v 0)) (r (v 1)) (r (v 2))).const_mul (l.val:ℝ)).add
    ((m.const_mul τ⁻¹).add (recoil_limit (x := x) hl ht (g _ u.1) a (v 0) (v 1) (v 2)))
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t.2 a) v)
    (w.congr fun i => ((x i).out4 ht a v).symm)

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
