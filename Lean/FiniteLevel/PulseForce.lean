import PulseWave
/-!
# Exact four-face decomposition of the local response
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

variable (x : Base N)
def force (b : Sample N) : ℝ :=
  (flux e x (x,0) b + flux e x (previous x 0,0) b) +
  (flux e x (x,1) b + flux e x (previous x 1,1) b)

def incidentSlots :=
  [slot e (x,0),slot e (previous x 0,0),slot e (x,1),slot e (previous x 1,1)]

lemma force_cont : Continuous (force e x) :=
  ((flux_cont e x _).add (flux_cont e x _)).add ((flux_cont e x _).add (flux_cont e x _))

lemma phase (a : Line N) (r : ℝ) :
    Factor (fun U => wave (r * force e x (U,a))) := by
  simp only [force,mul_add,wave_add]
  exact ((local_wave e x _ a r).mul (local_wave e x _ a r)).mul
    ((local_wave e x _ a r).mul (local_wave e x _ a r))

lemma split_action (d : NoSelf N) (β t : ℝ) (b : Sample N) :
    change e β x t b * (Real.exp (-(4*Charge.fee β t)) : ℂ) =
      wave (β * Real.sinh t * force e x b) *
        penalty (Charge.fee β t) (incidentSlots e x) b.1 := by
  change (∏ i, shiftFactor e x β t b 0 i) * _ = _
  have h (i : Fin 2) := wave_shift e x (x,i) d (Or.inl rfl) β t b
  have r (i : Fin 2) := wave_shift e x (previous x i,i) d (Or.inr (previous_next x i)) β t b
  have l (u : ℝ) : (Real.exp (-(4*u)) : ℂ) = (Real.exp (-u) : ℂ)^4 := by
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    norm_num
  rw [combine e x d,l]
  simp only [force,mul_add,wave_add,incidentSlots,penalty,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil]
  have y := congrArg₂ (· * ·) (congrArg₂ (· * ·) (h 0) (r 0)) (congrArg₂ (· * ·) (h 1) (r 1))
  convert y using 1 <;> ring

#print axioms force_cont
#print axioms phase
#print axioms split_action

end Pulse
end YMCS.Torus.WilsonLoop.Time
