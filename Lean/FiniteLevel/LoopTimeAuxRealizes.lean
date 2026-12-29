import LoopTimeAuxRepTensor
/-!
# Any finite family of static charges and fermion copies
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

def Realizes (e : (N 2).val = n+1) (f : Field N → ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (ρ : Line N → Mat K)
      (M : Links N → Mat K), Representation e f ρ M

lemma Realizes.mul (a : Realizes e f) (b : Realizes e h) :
    Realizes e (fun U => f U * h U) := by
  obtain ⟨K,i,u,R,F,v⟩ := a
  obtain ⟨L,j,w,S,G,z⟩ := b
  exact ⟨K × L,inferInstance,inferInstance,_,_,v.tensor z⟩

lemma Realizes.pow (a : Realizes e f) (r : ℕ) :
    Realizes e (fun U => f U ^ r) := by
  induction r with
  | zero =>
    simp only [pow_zero]
    exact ⟨Unit,inferInstance,inferInstance,_,_,trivial_rep⟩
  | succ r h =>
    simp only [pow_succ]
    exact h.mul a

variable (e : (N 2).val = n+1)

theorem realizes_circuits (L : List (Base N)) : Realizes e (circuits e L) := by
  induction L with
  | nil => exact ⟨Unit,inferInstance,inferInstance,_,_,trivial_rep⟩
  | cons x xs h =>
    have a : Realizes e (signal e x) := ⟨Hub,inferInstance,inferInstance,_,_,wire_rep e x⟩
    exact a.mul h

theorem realizes_charged (k : ℕ) (L : List (Base N)) :
    Realizes e (fun U => (dirac U).det ^ k * circuits e L U) := by
  have a : Realizes e (fun U => (dirac U).det) := ⟨_,inferInstance,⟨(Fock.subsetEquiv _).symm ∅⟩,_,_,fermion_rep e⟩
  exact (a.pow k).mul (realizes_circuits e L)

end Aux
end Charge

#print axioms Charge.Aux.Realizes.mul
#print axioms Charge.Aux.Realizes.pow
#print axioms Charge.Aux.realizes_circuits
#print axioms Charge.Aux.realizes_charged

end YMCS.Torus.WilsonLoop.Time
