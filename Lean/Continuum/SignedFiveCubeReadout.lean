import SignedFiveRankProbes
/-! Two actual accepted integrals determine the limiting multiplicity within a certified band. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
open Five.Exterior.LimitRank
variable {z A : ℝ}
def cubeRatio (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ s : ℝ) (i : ℕ) :=
  let Z := fiveModulus k (activeRoute o p o.val θ) (testGrid o θ s i)
  Z 1 1 1 ^ 8 / Z 2 2 2

theorem ratio_limit (p : 0 < τ) (c : Candidate 1 k P) (w : 1 < o.val)
    (t₀ : 0 < θ) (b₀ : θ < 1) (v : 0 < s) :
    Tendsto (cubeRatio k o p θ s) atTop (𝓝 (Real.exp (cubeCost (Five.box P s)))) := by
  have a : Reliable k (activeRoute o p o.val θ) :=
    reliable_route o p (measured_grows o p (grid_unlimited w t₀)) k
  have l := rung_grid_limit w t₀.le b₀ (cell_live v v v)
  refine ((a.cube_limits v c).rexp.comp l).congr' ?_
  filter_upwards [l.eventually (a.five_exp v Five.pt111),
    l.eventually (a.five_exp v Five.pt222)] with i e f
  simp only [cubeRatio,testGrid,Function.comp_apply,cubeCost,Real.exp_sub]
  rw [← e,← f,← Real.exp_nat_mul]
  norm_num

theorem ratio_large (v : 0 < s) (i : 0 < r) (h : Uniform (Five.box P s) z (Real.log r)) :
    Tendsto (fun L => Real.exp (cubeCost (Five.box P L))) atTop (𝓝 ((r:ℝ)^7)) := by
  have t : Tendsto (fun b : ℝ => b / s) atTop atTop := tendsto_id.atTop_div_const v
  have e := ((cube_multiplicity h).comp t).rexp
  have a : Real.exp (7 * Real.log r) = (r:ℝ)^7 := by
    have f := Real.exp_nat_mul (Real.log r) 7
    rw [Real.exp_log (by positivity : (0:ℝ) < r)] at f
    simpa using f
  rw [a] at e
  simpa only [Function.comp_apply,div_mul_cancel₀ _ v.ne'] using e

end YMCS.Marked.Shell.LocalPhase
end
