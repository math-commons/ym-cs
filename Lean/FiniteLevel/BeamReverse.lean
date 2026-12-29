import BeamPositive
import LoopTimeAuxReverseBound
/-!
# The reverse wire has the same positivity and transfer approximation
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


open Plane
open Vacuum.Forest.Coupling
variable {n j k : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)
variable {ρ : Line N → Mat J} {M : Links N → Mat J}
    {B : Fin (n+1) → Links N → Mat J}
    {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → Links N → ℂ}

variable [DecidableEq J] {V : Mat J} 
    (p : Bool) {F : Field N → ℂ}
variable (x : Base N)

def reverseAmplitude (β : ℝ) (k : ℕ) (t : Aux.T n) :=
  ∫ U, (Torus.gauge β U:ℂ) * (returned e x p p 0 t U * (dirac U).det ^ k) ∂prior N

def reverseProfile (β : ℝ) (k : ℕ) (t : Aux.T n) :=
  reverseAmplitude e p x β k t / Z N β ((k+1:ℕ):ℤ)

theorem reverseModel (a : 0 ≤ β) (k : ℕ) :
    Approximated p (reverseAmplitude e p x β k) := by
  have l (g) : Commute (emitGate p x) (carrier x g) := (emit_comm _ _ _).symm
  have r (g) : Commute (emitGate p x)ᴴ (carrier x g) := (absorb_comm p x g).symm
  have w : Realizes e (fun U => (dirac U).det^k) := by
    simpa only [circuits,List.map_nil,List.prod_nil,mul_one] using realizes_charged e k []
  have h := approximate e p a (carrier_rep e x) l r w
  have u (t) : returned e x p p 0 t =
      Track.full e (carrier x) (markedSteps (emitGate p x) p t coupledWeight) :=
    returned_eq e x p p 0 t
  unfold reverseAmplitude
  simp_rw [u]
  exact h

theorem reverse_cap (d : EvenBox N) (a : 1 ≤ β) (k : ℕ) (t : Aux.T n) :
    ‖reverseProfile e p x β k t‖ ≤ 12 := by
  have b := returned_bound e x p p 0 t d a k (f:=fun _ _ => 1)
    (fun _ => continuous_const) (by simp)
  simpa only [lineMean,Watch.spatial,prod_const_one,one_mul] using! b



theorem reverse_positive (d : EvenBox N) (b : 1 ≤ β) (k : ℕ) (t : Aux.T n) :
    0 ≤ reverseProfile e p x β k t := by
  obtain ⟨W,a,h⟩ := reverseModel e p x (zero_le_one.trans b) k
  have y : 0 ≤ reverseAmplitude e p x β k t := by
    refine ge_of_tendsto (h t) (Eventually.of_forall fun i => ?_)
    obtain ⟨D,r⟩ := (a i).table
    rw [r]
    apply Complex.zero_le_real.mpr
    exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (D.pos _) (pow_nonneg (D.left _) _))
      (pow_nonneg (D.right _) _)
  rw [reverseProfile,div_eq_mul_inv]
  exact mul_nonneg y (inv_nonneg.mpr (real_norm d b (k+1)).le)

theorem returned_pos (d : EvenBox N) (b : 1 ≤ β) (k : ℕ) (t : Aux.T n) :
    0 ≤ lineMean e β k (fun _ _ => 1) (returned e x p p 0 t) := by
  simpa only [lineMean,Watch.spatial,prod_const_one,one_mul] using! reverse_positive e p x d b k t

#print axioms reverseModel
#print axioms reverse_cap
#print axioms returned_pos

end Beam
end YMCS.Torus.WilsonLoop.Time
