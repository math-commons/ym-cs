import DepthPath

/-! Triangular solution at each fixed fine grid. The graph derivatives
are common through order p-2 when the action is common below p. -/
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
variable {x y : ℕ → Transition l τ M}

abbrev Transition.joint (s : Transition l τ M) : JointPoint l M → ℝ := s.sel.jointEnergy

lemma path_below (hl : 2 ≤ l.val) (ht : 0 < τ) (hx : Grows x) (hy : Grows y)
    (h : Below (p+1) (fun i => (x i).old.action) (fun i => (y i).old.action)) :
    Below p (fun i => (x i).path) (fun i => (y i).path) := by
  have c : ∀ i, Critical (x i).joint (x i).path
      (ContinuousLinearMap.fst ℝ _ _) (assemble M) := fun i => (x i).critical ht
  have c' : ∀ i, Critical (y i).joint (y i).path
      (ContinuousLinearMap.fst ℝ _ _) (assemble M) := fun i => (y i).critical ht
  induction p with
  | zero => intro k g; omega
  | succ p ih =>
    have u := ih (h.weaken (Nat.le_succ _))
    intro k g v
    by_cases w : k < p
    · exact u k w v
    obtain rfl : k = p := by omega
    by_cases z : k = 0
    · subst k
      simp only [dAt,iteratedFDeriv_zero_apply]
      exact (YMCS.Variation.Depth.Joint.const 0).congr
        (fun i => (c i).base.symm) (fun i => (c' i).base.symm)
    by_cases z' : k = 1
    · subst k
      simp only [dAt,iteratedFDeriv_one_apply]
      exact ⟨_,tangent_limit hl ht hx (v 0),tangent_limit hl ht hy (v 0)⟩
    have j : 2 ≤ k := by omega
    exact vertical_joint hl ht hx hy _ _ (fun i => YMCS.Variation.Depth.free (c i) j v)
      (fun i => YMCS.Variation.Depth.free (c' i) j v)
      (fun q => force_joint c c' (joint_below h) u j v (w := highPulse q) rfl)

lemma Transition.outgoing (s : Transition l τ M) (v : Fin p → Vars M) :
    s.next.form p v = dAt p (s.joint ∘ s.path) v := by
  have h : s.next.action =ᶠ[𝓝 0] s.joint ∘ s.path := value_eq s.B
  exact DFunLike.congr_fun (d_agree h p) v

def Transition.linear (s : Transition l τ M) (a : Vars M) :=
  fineInput l M (D₁ s.path 0 a)

def linearLimit (l : ℕ+) (τ : ℝ) (a : Vars M) :=
  fineInput l M (assemble M a,limitResponse l τ (assemble M a))

lemma linear_limit (hl : 2 ≤ l.val) (ht : 0 < τ) (hx : Grows x) (v : Vars M) :
    Tendsto (fun i => (x i).linear v) atTop (𝓝 (linearLimit l τ v)) :=
  ((fineInput l M).continuous.tendsto _).comp (tangent_limit hl ht hx v)

def supplement (s : Transition l τ M) (v : Fin p → Vars M) :=
  s.next.form p v - (l.val:ℝ) * s.old.form p (s.linear ∘ v)

theorem supplement_joint (hl : 2 ≤ l.val) (ht : 0 < τ) (hx : Grows x) (hy : Grows y)
    (h : Below p (fun i => (x i).old.action) (fun i => (y i).old.action))
    (hp : 3 ≤ p) (v : Fin p → Vars M) :
    YMCS.Variation.Depth.Joint (fun i => supplement (x i) v) (fun i => supplement (y i) v) := by
  cases p with
  | zero => omega
  | succ p =>
    have c : ∀ i, Critical (x i).joint (x i).path
        (ContinuousLinearMap.fst ℝ _ _) (assemble M) := fun i => (x i).critical ht
    have c' : ∀ i, Critical (y i).joint (y i).path
        (ContinuousLinearMap.fst ℝ _ _) (assemble M) := fun i => (y i).critical ht
    have a := envelope_joint c c' (joint_below h) (path_below hl ht hx hy h) (by omega) v
    let j : (Fin (p+1) → JointPoint l M) → ℝ := fun w =>
      τ⁻¹ * ∑ e : Site M × Axis, dAt (p+1) (Susceptibility.cost l e) w
    have t : Continuous j := continuous_const.mul (continuous_finsetSum _ fun e _ =>
      (dAt (p+1) (Susceptibility.cost l e)).cont)
    have b : YMCS.Variation.Depth.Joint (fun i => D₁ (x i).path 0 ∘ v)
        (fun i => D₁ (y i).path 0 ∘ v) := YMCS.Variation.Depth.Joint.pi fun q =>
      ⟨_,tangent_limit hl ht hx (v q),tangent_limit hl ht hy (v q)⟩
    have e (s : Transition l τ M) : outerRest s.joint s.path v + j (D₁ s.path 0 ∘ v) =
        supplement s v := by
      unfold outerRest supplement
      rw [s.outgoing]
      have eq : dAt (p+1) s.joint (D₁ s.path 0 ∘ v) =
          (l.val:ℝ) * s.old.form (p+1) (s.linear ∘ v) + j (D₁ s.path 0 ∘ v) := s.split _
      rw [eq]
      abel
    exact (a.add (b.map t)).congr (fun i => e (x i)) (fun i => e (y i))

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
