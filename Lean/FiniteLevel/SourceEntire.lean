import SourceNonzero
/-!
# Exponential generating functions for signed subset energies
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

open Torus.WilsonLoop.Time

def sumField (S : Finset (Place N)) : Ribbon.Weight N :=
  ⟨fun U => ↑(∑ e ∈ S, mark true e U),
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun _ _ => mark_cont _ _)⟩

lemma exponential (S : Finset (Place N)) (z : ℂ) :
    total S z = NormedSpace.exp (z • sumField S) := by
  ext U
  have e : Continuous (ContinuousMap.evalAlgHom ℂ ℂ U : Ribbon.Weight N → ℂ) :=
    (ContinuousMap.evalCLM ℂ U : Ribbon.Weight N →L[ℂ] ℂ).continuous
  rw [total_apply,Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.map_exp _ e (z • sumField S)).symm

theorem total_deriv (S : Finset (Place N)) (z : ℂ) :
    HasDerivAt (total S) (total S z * sumField S) z := by
  rw [show total S = fun w => NormedSpace.exp (w • sumField S) from funext (exponential S)]
  exact hasDerivAt_exp_smul_const _ _

def weighted (β : ℝ) (k : ℤ) (L : List (Layer N 2)) (S : Finset (Place N)) (m : ℕ) (z : ℂ) :=
  pairing β k L (total S z * sumField S ^ m)

lemma weighted_deriv (β : ℝ) (k : ℤ) (L : List (Layer N 2)) (S : Finset (Place N))
    (m : ℕ) (z : ℂ) :
    HasDerivAt (weighted β k L S m) (weighted β k L S (m+1) z) z := by
  have f := ((hasDerivAt_const z (pairing β k L)).clm_apply
    ((total_deriv S z).mul_const (sumField S ^ m)))
  rw [zero_apply,zero_add,mul_assoc,← pow_succ'] at f
  exact f

theorem sequence (β : ℝ) (k : ℤ) (L : List (Layer N 2)) (S : Finset (Place N)) (m : ℕ) :
    iteratedDeriv m (reading β k L S) = weighted β k L S m := by
  induction m with
  | zero =>
    ext z
    simp [reading,weighted]
  | succ m ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun z => (weighted_deriv β k L S m z).deriv

theorem entire (β : ℝ) (k : ℤ) (L : List (Layer N 2)) (S : Finset (Place N)) :
    Differentiable ℂ (reading β k L S) :=
  (pairing β k L).differentiable.comp (fun z => (total_deriv S z).differentiableAt)

#print axioms exponential
#print axioms total_deriv
#print axioms weighted_deriv
#print axioms sequence
#print axioms entire

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
