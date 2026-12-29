import PulseFubini
/-!
# Averaging the local action estimate over the color frame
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
def Fourier (β : ℝ) (k : ℕ) (r : ℝ) :=
  ∫ b, density β k b.1 * wave (r * force e x b) ∂lawSample N

lemma change_cont (β t : ℝ) : Continuous (change e β x t) :=
  continuous_finsetProd _ (fun i _ => shift_cont e x β t 0 i)

open Vacuum.Forest
lemma undo (d : EvenBox N) {c D : ℝ} (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (t : ℝ) :
    ‖Fourier e x β k (β * Real.sinh t) -
      shifted e β k x t * (Real.exp (-(4*Charge.fee β t)) : ℂ)‖ ≤
        4 * (Real.exp c * (Charge.fee β t * (2/β))) * ‖Z N β k‖ := by
  let P (s : Sample N) := wave (β * Real.sinh t * force e x s)
  let Q (s : Sample N) := change e β x t s * (Real.exp (-(4*Charge.fee β t)) : ℂ)
  have a : Continuous P := wave_cont.comp (continuous_const.mul (force_cont e x))
  have j : Continuous Q := (change_cont e x β t).mul continuous_const
  have u : Continuous (fun s : Sample N => density β k s.1) :=
    (density_continuous β k).comp continuous_fst
  have z : 0 ≤ Charge.fee β t := mul_nonneg (by linarith) (sub_nonneg.mpr (Real.one_le_cosh _))
  have h : shifted e β k x t * (Real.exp (-(4*Charge.fee β t)) : ℂ) =
      ∫ s, density β k s.1 * Q s ∂lawSample N := by
    rw [shifted,← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by dsimp [Q];ring
  have up : Continuous (fun s : Sample N => density β k s.1 * P s) := u.mul a
  have uq : Continuous (fun s : Sample N => density β k s.1 * Q s) := u.mul j
  rw [h]
  refine average_norm up uq fun l => ?_
  simp only [Q,split_action e x (no_self d)]
  have r := remove d p b w z (incidentSlots e x) (phase e x l (β * Real.sinh t))
  simpa only [P,sample,incidentSlots,List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,
    Nat.cast_one,zero_add,show (1:ℝ)+1+1+1 = 4 by norm_num] using r

#print axioms change_cont
#print axioms undo

end Pulse
end YMCS.Torus.WilsonLoop.Time
