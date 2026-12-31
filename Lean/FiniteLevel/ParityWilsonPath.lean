import ParityWilsonLimit
import SchurHighLift
import LogCoordinates
/-!
# The exponential path of the physical displacement

The projective tangent to Colour.move at the unit link is the identity.
Filling the free coordinates with zeros on the tree gives exactly the
high input used by the Gaussian splitting.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}
open YMCS.Torus.Cells

def path (A : Fields N) (t : ℝ) : Field N :=
  fun e => Angular.put (t • asSpace A e)

def coordinates (A : Fields N) (t : ℝ) : Vars N :=
  fun j => Angular.test (t • asSpace A j.1) j.2

lemma coordinates_zero (A : Fields N) : coordinates A 0 = 0 := by
  funext j
  simp [coordinates,Angular.test_zero]

lemma coordinates_smooth (A : Fields N) : ContDiffAt ℝ ω (coordinates A) 0 := by
  apply contDiffAt_pi.mpr
  intro j
  have c : ContDiffAt ℝ ω (fun t : ℝ => t • asSpace A j.1) 0 :=
    contDiffAt_id.smul contDiffAt_const
  have z : ContDiffAt ℝ ω Angular.test ((0:ℝ) • asSpace A j.1) := by
    rw [zero_smul]; exact Angular.analytic
  exact contDiffAt_pi.mp (z.comp (f:=fun t : ℝ => t • asSpace A j.1) 0 c) j.2

lemma coordinates_deriv (A : Fields N) : HasDerivAt (coordinates A) (pack N A) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  exact hasDerivAt_pi.mp (Angular.ray (asSpace A j.1)) j.2

theorem path_origin (A : Fields N) : path A 0 = 1 := by
  funext e
  simp [path,Angular.put_zero]

theorem path_lift (A : Fields N) :
    ∀ᶠ t in 𝓝 (0:ℝ), Vacuum.lift (assemble N (coordinates A t)) = path A t := by
  have c : Tendsto (path A) (𝓝 0) (𝓝 1) := by
    rw [← path_origin A]
    exact (Slice.limit_fields (U := path A) (x := 0) (by
      intro u i j
      have g : Vacuum.Germ.LinkAt Angular.put ((0:ℝ) • asSpace A u) := by
        rw [zero_smul]; exact Angular.put_at
      exact (g i j).comp (f:=fun t : ℝ => t • asSpace A u) (0:ℝ) (contDiffAt_id.smul contDiffAt_const)))
  exact c.eventually recover_near

theorem path_phase (A : Fields N) :
    Tendsto (fun t => phase (coordinates A t) / t^2) (𝓝[≠] 0) (𝓝 (quadratic N A)) :=
  phase_limit (coordinates_smooth A) (coordinates_zero A) A (coordinates_deriv A)

theorem path_displace {l : ℕ+} {M : Shape} (v : Space2 l M) (t : ℝ) :
    displace l M 1 (t • v).ofLp = path (filled v) t := by
  funext e
  change _ = Angular.put (t • fill v e)
  simp only [Slice.displace,fill,Pi.one_apply,mul_one]
  split
  · rw [smul_zero,Angular.put_zero]
  rfl

#print axioms coordinates_deriv
#print axioms path_lift
#print axioms path_phase
#print axioms path_displace
end YMCS.Curvature.Block.Wilson
end
