import TiltMaximum
import Mathlib.Analysis.Real.Pi.Bounds
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

variable {X : Type} [TopologicalSpace X] {S : Set X}
  {P Q : X → ℂ} {o : X} {u v ξ : ℂ} {ε c K : ℝ} {d : ℕ}

lemma log_small {z : ℂ} (h : ‖z‖ ≤ 1) : log (exp z) = z := by
  have b := abs_le.mp ((abs_im_le_norm z).trans h)
  exact Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

/-- There is no continuity requirement on the small logarithm witness.
In particular the gauge producing that witness can depend on the point. -/
lemma lift_small (s : IsPreconnected S) (h : ContinuousOn P S)
    (p : o ∈ S) (b : P o = 0) (a : c < 1)
    (e : ∀ x ∈ S, ∃ z, ‖z‖ ≤ c ∧ exp (P x) = exp z) :
    ∀ x ∈ S, ‖P x‖ ≤ c := by
  have cn : 0 ≤ c := by
    obtain ⟨z,w,_⟩ := e o p
    exact (norm_nonneg z).trans w
  intro x hx
  by_contra! w
  have r : c < min 1 ‖P x‖ := lt_min a w
  have g : min 1 ‖P x‖ ∈ Set.Icc ‖P o‖ ‖P x‖ := by
    rw [b,norm_zero]
    exact ⟨cn.trans r.le,min_le_right _ _⟩
  obtain ⟨y,y₀,t⟩ := s.intermediate_value p hx h.norm g
  obtain ⟨z,hz,f⟩ := e y y₀
  have y₁ : ‖P y‖ ≤ 1 := t.le.trans (min_le_left _ _)
  have k := congrArg log f
  rw [log_small y₁,log_small (hz.trans a.le)] at k
  rw [← k] at hz
  exact r.not_ge (t.ge.trans hz)

/-- Error in units of the entire upstairs box. A single unit scalar
can be retained across all fields. No choice of a d-th root is made. -/
def Near (ξ : ℂ) (ε : ℝ) (u v : ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ ≤ ε ∧ u = v * ξ * exp z

lemma Near.raise (a : Near ξ ε u v) (h : ε ≤ c) : Near ξ c u v := by
  obtain ⟨z,w,g⟩ := a
  exact ⟨z,w.trans h,g⟩

lemma Near.compare (a : Near ξ ε u v) (nz : u ≠ 0)
    {x y : ℂ} (b : Near ξ ε (u*exp x) (v*exp y)) :
    ∃ w : ℂ, ‖w‖ ≤ 2*ε ∧ exp (x-y) = exp w := by
  obtain ⟨z,h,f⟩ := a
  obtain ⟨r,k,g⟩ := b
  refine ⟨r-z,(norm_sub_le ..).trans (by linarith only [h,k]),?_⟩
  rw [exp_sub,exp_sub,div_eq_div_iff (exp_ne_zero _) (exp_ne_zero _)]
  apply mul_left_cancel₀ nz
  rw [← mul_assoc,g,f]
  ring

theorem lift_packets (s : IsPreconnected S) (p : o ∈ S)
    (hp : ContinuousOn P S) (hq : ContinuousOn Q S)
    (z : P o = 0) (w : Q o = 0) (m : 2*ε < 1) (nz : u ≠ 0)
    (g : ∀ x ∈ S, Near ξ ε (u*exp (P x)) (v*exp (Q x))) :
    Near ξ ε u v ∧ ∀ x ∈ S, ‖P x - Q x‖ ≤ 2*ε := by
  have a := g o p
  rw [z,w,exp_zero,mul_one,mul_one] at a
  exact ⟨a,lift_small s (hp.sub hq) p (sub_eq_zero.mpr (z.trans w.symm)) m
    (fun x hx => a.compare nz (g x hx))⟩

end TiltDisk
end YMCS.SignedCover
end
