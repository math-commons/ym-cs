import WatchLimit
import LoopTimeChargeNormalize
/-!
# A finite-alphabet uniform estimate after taking the cutoff limit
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

lemma answer_bound (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) (x : Base N) :
    ‖answer e B f β k x 0‖ ≤ ‖Z N β k‖ := by
  have z := norm_pos_iff.mpr (real_norm d p k).ne'
  obtain ⟨F,h⟩ := Factor.unit N
  have y := Facet.Tests.history d β k F (dates e B f)
  rw [expectation,norm_div,div_le_one z] at y
  rw [unmarked]
  simpa only [on_dates,h,mul_one,Pulse.sample] using y

lemma unrotated_limit (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) (x : Base N) :
    Tendsto (fun j => markedTest B β j k n x f 0) atTop (𝓝 (answer e B f β k x 0)) := by
  have a := zero_le_one.trans p
  have h := answer_limit e B f (no_self d) a k x 0
  refine h.congr (fun j => ?_)
  simpa only [angle,Complex.ofReal_zero,zero_mul] using compact_angle e B f (no_self d) a j k x 0

variable [Fintype L] [Nonempty L]

lemma preliminary (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) (x : Base N) {z : ℂ}
    (v : 2*k*‖z‖ ≤ 1) {ε : ℝ} (l : 0 < ε) :
    ‖answer e B f β k x z - answer e B f β k x 0‖ ≤ (2*k*‖z‖)^2 * (‖Z N β k‖+ε) := by
  have a := zero_le_one.trans p
  have h := answer_limit e B f (no_self d) a k x
  have u (g : Fin (n+1) → L) :
      ∀ᶠ j in atTop, ‖markedTest B β j k n x g 0‖ ≤ ‖Z N β k‖+ε :=
    (unrotated_limit e B g d p k x).norm.eventually
      (ge_mem_nhds ((answer_bound e B g d p k x).trans_lt (lt_add_of_pos_right _ l)))
  apply le_of_tendsto ((h z).sub (h 0)).norm
  filter_upwards [eventually_all.mpr u] with j y
  obtain ⟨r,t⟩ := d 2
  unfold endIndex at t
  have q : n+1 = (r+2)+(r+2) := by omega
  exact (represented B a j k n x).bound q y f (flip B β j k n x f)
    ((numbered_sep e B f a j k x).entire _) (compact_angle e B f (no_self d) a j k x) v

#print axioms answer_bound
#print axioms unrotated_limit
#print axioms preliminary

end Watch
end YMCS.Torus.WilsonLoop.Time
