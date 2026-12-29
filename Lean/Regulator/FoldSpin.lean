import FifthMoment
import AngularInverse
import InnerAngularBall
import FacePrice
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.Vacuum.Forest.Fold
open Slice Comparison YMCS.LatticePaths YMCS.Torus.Vacuum.Germ Prediction
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Ward YMCS.Ward.Path YMCS.Ward.Link
open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost
open YMCS.Degrees YMCS.SeriesGradient
open Slice.Continuation
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε t b ρ L : ℝ}
variable {x y : Site M} {g : Frames M} {μ C : ℝ}

abbrev Spin := Angular.R × Angular.R × Angular.R

def translated (a : Spin) :=
  Angular.angle (Angular.put a.1 * Angular.put a.2.1 * (Angular.put a.2.2)⁻¹)

lemma analytic_shift : ContDiffAt ℝ ω translated 0 := by
  have f (p : Spin → Angular.R) (h : ContDiffAt ℝ ω p 0) (e : p 0 = 0) :
      LinkAt (fun a => Angular.put (p a)) 0 := by
    intro i j
    have m := Angular.put_at i j
    rw [← e] at m
    exact m.comp _ h
  have a := f Prod.fst (by fun_prop) rfl
  have b := f (fun p => p.2.1) (by fun_prop) rfl
  have c := f (fun p => p.2.2) (by fun_prop) rfl
  exact Angular.analytic_angle ((a.mul b).mul c.rev) (by simp [Angular.put_zero])

lemma translated_zero : translated 0 = 0 := by
  simp [translated,Angular.put_zero,Angular.angle_one]

def SpinRadius (ρ δ : ℝ) :=
  ∀ x : Spin, ‖x‖ < δ → ContDiffAt ℝ ω translated x ∧ ‖translated x‖ < ρ

lemma spin_radius (p : 0 < ρ) : ∃ δ, 0 < δ ∧ δ ≤ ρ ∧ SpinRadius ρ δ := by
  have a := analytic_shift.eventually (by simp)
  have b := analytic_shift.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖translated 0‖ < ρ by simpa [translated_zero]))
  obtain ⟨δ,h,y⟩ := Metric.eventually_nhds_iff.mp (a.and b)
  exact ⟨min δ ρ,lt_min h p,min_le_right _ _, fun _ m => y (by simpa using m.trans_le (min_le_left δ ρ))⟩

end
end YMCS.Torus.Vacuum.Forest.Fold
