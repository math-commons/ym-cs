import LoopTimeAuxRepresentation
/-!
# Tensor closure of thermal representations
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

variable {e : (N 2).val = n+1} {f h : Field N → ℂ} {ρ : Line N → Mat I} {σ : Line N → Mat J}
  {A : Links N → Mat I} {B : Links N → Mat J}

omit [DecidableEq I] [DecidableEq J] in
lemma Representation.tensor (a : Representation e f ρ A) (b : Representation e h σ B) :
    Representation e (fun U => f U * h U) (fun g => ρ g ⊗ₖ σ g) (fun X => A X ⊗ₖ B X) := by
  refine ⟨rotation_tensor a.rotation b.rotation,?_,fun X => (a.positive X).kronecker
    (b.positive X),fun U => ?_⟩
  · exact continuous_matrix fun i j => (a.continuous.matrix_elem _ _).mul
      (b.continuous.matrix_elem _ _)
  · rw [← a.identity U,← b.identity U]
    simp only [Bridge.product,← mul_kronecker_mul,tensor_product,trace_kronecker]

lemma trivial_rep : Representation e (fun _ => 1) (fun _ => (1 : Mat Unit)) (fun _ => 1) := by
  have u : Rotation (Line N) Unit (fun _ => 1) :=
    ⟨fun _ _ => continuous_const,fun _ _ => by simp⟩
  refine ⟨u,continuous_const,fun _ => PosSemidef.one,fun _ => ?_⟩
  have w (t : T n) : partialProduct (fun _ => (1 : Mat Unit) * 1) t = 1 := by
    induction t using Fin.induction with
    | zero => simp [partialProduct]
    | succ i ih => rw [first,ih,Matrix.one_mul,Matrix.one_mul]
  rw [Bridge.product,w]
  simp

end Aux
end Charge

#print axioms Charge.Aux.Representation.tensor
#print axioms Charge.Aux.trivial_rep

end YMCS.Torus.WilsonLoop.Time
