import ForceDerivatives
import SourceCauchy
/-!
# All signed moments at once by the Cauchy estimate
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}
variable {R : ℝ} {w : ℂ}
open YMCS.Marked.FiniteLevel.Flow.Physical

theorem moments (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (y : Mirror.Funded N β k D c) (r : 1 ≤ R) (a : R^2 ≤ β)
    (q : 4*(k:ℝ)^2*R^2 ≤ β) (m : ℕ) :
    ‖forceMoment e x β k m - Bell.wickMoment 4 m‖ ≤
      m.factorial * (diskCost k c R/β) / R^m := by
  have u := entire e x β k
  have v := Bell.gaussian_entire 4
  have t := Mirror.Perturb.cauchy (show 0 < R by linarith) m
    (fun z _ => (u.sub v) z) (fun z h => disk e x d p b y r a q h)
  rw [iteratedDeriv_sub u.contDiff.contDiffAt v.contDiff.contDiffAt,derivatives,
    Bell.gaussian_moment] at t
  exact t

theorem all_disks (k : ℕ) (r : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧
    ∀ {N : Shape} {n : ℕ} (e : (N 2).val = n+1) (x : Base N) {β : ℝ},
      EvenBox N → 4 ≤ β → R^2 ≤ β → 4*(k:ℝ)^2*R^2 ≤ β → Real.log β ≤ LocalDet.BulkFree.volume N →
      (∀ z : ℂ, ‖z‖ ≤ R → ‖transform e x β k z - Bell.gaussian 4 z‖ ≤ C/β) ∧
      (∀ m : ℕ, ‖forceMoment e x β k m - Bell.wickMoment 4 m‖ ≤ m.factorial * (C/β) / R^m) := by
  obtain ⟨D,p⟩ := prices (c:=1) zero_lt_one
  refine ⟨diskCost k (Mirror.fee k D) R,by unfold diskCost faceCost amp;positivity,?_⟩
  intro N n e x β d b a q h
  have y := Mirror.fund p k h
  exact ⟨fun _ z => disk e x d p b y r a q z,moments e x d p b y r a q⟩

#print axioms moments
#print axioms all_disks

end Pulse
end YMCS.Torus.WilsonLoop.Time
