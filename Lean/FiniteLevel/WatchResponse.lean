import WatchLimitBound
/-!
# The quadratic action response is uniform over all spatial histories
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

variable {L : Type} (B : Choices (Plane.Links N) L)
variable (f : Fin (n+1) → L)

variable [Fintype L] [Nonempty L]

theorem response (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) (x : Base N) {z : ℂ}
    (v : 2*k*‖z‖ ≤ 1) :
    ‖answer e B f β k x z - answer e B f β k x 0‖ ≤ (2*k*‖z‖)^2 * ‖Z N β k‖ := by
  have u : Tendsto (fun ε : ℝ => (2*k*‖z‖)^2 * (‖Z N β k‖+ε))
      (𝓝[>] 0) (𝓝 ((2*k*‖z‖)^2 * ‖Z N β k‖)) := by
    simpa using ((tendsto_const_nhds (x:=‖Z N β k‖)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0)))).const_mul
        ((2*k*‖z‖)^2)
  apply ge_of_tendsto u
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact preliminary e B f d p k x v h

#print axioms response

end Watch
end YMCS.Torus.WilsonLoop.Time
