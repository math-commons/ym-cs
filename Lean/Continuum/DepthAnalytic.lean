import DepthCircle
import TiltLift
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! An anchored logarithm is holomorphic in the trial input. Use
Schwarz on the ratio of two exponentials, uniformly on the real cap.
Continuity of the individual site allocations is unnecessary. -/
set_option autoImplicit false
open Filter Topology Metric Set
open YMCS.SignedCover.TiltDisk
namespace YMCS.AnalyticHistory
noncomputable section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    {U : Set ℂ} {K : ℝ} {f : ℂ → C(X,ℂ)} {w : ℂ}

omit [CompactSpace X] [PreconnectedSpace X] in
lemma relative_schwarz (b : ∀ z ∈ U, ∀ x, ‖f z x‖ ≤ K)
    (d : ∀ x, DifferentiableOn ℂ (fun z => Complex.exp (f z x)) U)
    {r : ℝ} (p : 0 < r) (a : ball w r ⊆ U) {z} (hz : z ∈ ball w r) (x : X) :
    dist (Complex.exp (f z x - f w x)) 1 ≤ (Real.exp (K+K)+1)/r * dist z w := by
  let g := fun y => Complex.exp (f y x - f w x)
  have e : g w = 1 := by simp [g]
  have m : DifferentiableOn ℂ g (ball w r) := by
    simp only [g,Complex.exp_sub]
    exact ((d x).mono a).div_const _
  have h : MapsTo g (ball w r) (closedBall (g w) (Real.exp (K+K)+1)) := by
    rw [e]
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ norm_one.le)
    unfold g
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      ((norm_sub_le ..).trans (add_le_add (b y (a hy) x) (b w (a (mem_ball_self p)) x))))
  simpa only [e] using Complex.dist_le_div_mul_dist_of_mapsTo_ball m h hz

lemma anchor_cont (o : X) (zero : ∀ z ∈ U, f z o = 0) (op : IsOpen U)
    (b : ∀ z ∈ U, ∀ x, ‖f z x‖ ≤ K)
    (d : ∀ x, DifferentiableOn ℂ (fun z => Complex.exp (f z x)) U)
    (hw : w ∈ U) : ContinuousAt f w := by
  obtain ⟨r,p,a⟩ := Metric.isOpen_iff.mp op w hw
  apply Metric.continuousAt_iff.mpr
  intro ε h
  let t := min (ε/2) (1/2)
  have ht : 0 < t := lt_min (half_pos h) (by norm_num)
  have ht₁ : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨δ,i,j⟩ := Metric.continuousAt_iff.mp
    (continuousAt_clog Complex.one_mem_slitPlane) t ht
  let C := (Real.exp (K+K)+1)/r
  have g : 0 < C := by unfold C; positivity
  refine ⟨min r (δ/C),lt_min p (div_pos i g),?_⟩
  intro z h₁
  obtain ⟨v,u⟩ := lt_min_iff.mp h₁
  have hz := a (show z ∈ ball w r from v)
  let q : X → ℂ := fun x => f z x - f w x
  have e : q o = 0 := by simp only [q,zero z hz,zero w hw,sub_self]
  have localLog (x : X) (_ : x ∈ univ) :
      ∃ y : ℂ, ‖y‖ ≤ t ∧ Complex.exp (q x) = Complex.exp y := by
    have y : dist (Complex.exp (q x)) 1 < δ :=
      (relative_schwarz b d p a v x).trans_lt ((lt_div_iff₀' g).mp u)
    refine ⟨_,?_,(Complex.exp_log (Complex.exp_ne_zero (q x))).symm⟩
    simpa only [Complex.log_one,dist_zero_right] using (j y).le
  have u₀ := lift_small isPreconnected_univ
    ((f z).continuous.sub (f w).continuous).continuousOn (mem_univ o) e ht₁ localLog
  rw [dist_eq_norm]
  exact ((ContinuousMap.norm_le _ ht.le).mpr fun x => u₀ x (mem_univ x)).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self h))

lemma anchor_diff (o : X) (zero : ∀ z ∈ U, f z o = 0) (op : IsOpen U)
    (b : ∀ z ∈ U, ∀ x, ‖f z x‖ ≤ K)
    (d : ∀ x, DifferentiableOn ℂ (fun z => Complex.exp (f z x)) U) (x : X) :
    DifferentiableOn ℂ (fun z => f z x) U := by
  intro z hz
  have h := anchor_cont o zero op b d hz
  have a : ContinuousAt (fun w => f w x) z :=
    (ContinuousMap.evalCLM ℝ (M := ℂ) x).continuous.continuousAt.comp h
  have v : DifferentiableAt ℂ (fun w => Complex.exp (f w x - f z x)) z := by
    simp only [Complex.exp_sub]
    exact ((d x).differentiableAt (op.mem_nhds hz)).div_const _
  have s := v.clog (by simp [Complex.one_mem_slitPlane])
  have u := (a.sub_const (f z x)).norm
  apply DifferentiableAt.differentiableWithinAt
  apply (s.add_const (f z x)).congr_of_eventuallyEq
  filter_upwards [u.eventually (gt_mem_nhds (show ‖f z x - f z x‖ < 1 by simp))] with w hw
  exact (by rw [log_small hw.le,sub_add_cancel])

end
end YMCS.AnalyticHistory
