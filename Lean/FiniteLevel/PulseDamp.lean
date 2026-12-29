import PulseCost
/-!
# Uniform telescoping through a list of local plaquette factors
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

open Vacuum.Forest
variable {β c D t : ℝ} {k : ℤ} {f g : Field N → ℂ}

def penalty (t : ℝ) (L : List (Place N)) (U : Field N) :=
  (L.map (fun i => damp t i U)).prod

lemma penalty_cons (t : ℝ) (i : Place N) (L : List (Place N)) (U : Field N) :
    penalty t (i::L) U = damp t i U * penalty t L U := by simp [penalty]

lemma remove (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Mirror.Funded N β k D c)
    (v : 0 ≤ t) (L : List (Place N)) (a : Factor f) :
    ‖sample β k f - sample β k (fun U => f U * penalty t L U)‖ ≤
      L.length * (Real.exp c * (t * (2/β))) * ‖Z N β k‖ := by
  induction L generalizing f with
  | nil => simp [penalty]
  | cons i L ih =>
    simp only [penalty_cons,← mul_assoc,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (sample β k (fun U => f U * damp t i U)) _).trans ?_
    refine (add_le_add (expense d p b w v a i) (ih (a.mul (damp_factor v i)))).trans_eq ?_
    ring

#print axioms remove

end Pulse
end YMCS.Torus.WilsonLoop.Time
