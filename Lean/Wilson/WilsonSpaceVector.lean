import WilsonSpaceDisk
/-!
# Holomorphic Wilson vectors and strong real-time derivatives in the entire open strip
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

variable [CompleteSpace E]

open Metric
open scoped Real NNReal ENNReal
variable {z w : ℂ} {R : ℝ}


include u

theorem Represents.analytic (p : ℕ) : AnalyticOnNhd ℂ (state φ p) zone := by
  intro z h
  obtain ⟨r,v,m⟩ := nhds_basis_closedBall.mem_iff.mp (zone_open.mem_nhds h)
  let R : ℝ≥0 := ⟨r,v.le⟩
  have a : ContinuousOn (state φ p) (sphere z R) :=
    fun _ b => (u.continuous_state p (m (sphere_subset_closedBall b))).continuousWithinAt
  have y := hasFPowerSeriesOn_cauchy_integral (a.circleIntegrable R.2) (show 0 < R from v)
  apply y.analyticAt.congr
  filter_upwards [ball_mem_nhds z v] with w b
  exact u.cauchy p m b

theorem Represents.orbit_deriv (p : ℕ) (h : z ∈ zone) (t : ℝ) :
    HasDerivAt (fun a : ℝ => u.evolution a (state φ p z))
      (Complex.I • deriv (state φ p) (z+t*Complex.I)) t := by
  simp_rw [u.evolve_state p h]
  have d := ((u.analytic p) _ (move_zone _ h t)).differentiableAt.hasDerivAt
  have r : HasDerivAt (fun a : ℝ => z+a*Complex.I) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const Complex.I).const_add z
  exact d.scomp t r

#print axioms Represents.analytic
#print axioms Represents.orbit_deriv
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
