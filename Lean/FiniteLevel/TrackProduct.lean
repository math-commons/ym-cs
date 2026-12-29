import TrackGauge
import LoopTimeAuxRepTensor
/-!
# Multiplying the charged trace by a spectator system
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

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


open Plane
open Vacuum.Forest.Coupling
variable {n j k : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)
variable {ρ : Line N → Mat J} {M : Links N → Mat J}
    {B : Fin (n+1) → Links N → Mat J}
    {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → Links N → ℂ}

open Charge.Aux
open scoped Kronecker
variable {σ : Line N → Mat I} {A : Links N → Mat I}
    {F H : Field N → ℂ}

variable [DecidableEq I]

lemma with_unit (z : ℂ) (L R M : Mat J) (V : Mat I) :
    z • ((L ⊗ₖ (1:Mat I)) * (M ⊗ₖ V) * (R ⊗ₖ (1:Mat I))) =
    (z • (L*M*R)) ⊗ₖ V := by
  rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext i j
  simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

lemma factor (a : Representation e H σ A) (U : Field N) :
    full e (fun g => ρ g ⊗ₖ σ g)
      (insertions (fun i => L i ⊗ₖ (1:Mat I)) (fun i => R i ⊗ₖ (1:Mat I))
        (fun x => M x ⊗ₖ A x) f) U =
      full e ρ (insertions L R M f) U * H U := by
  rw [← a.identity U]
  simp only [full,paths,slices,insertions,with_unit,Bridge.product]
  simp only [← mul_kronecker_mul,
    tensor_product,trace_kronecker]

omit [DecidableEq I] in
lemma plain (a : Representation e F ρ M) (β : ℝ) :
    sumPrior e β ρ (fun _ : Fin (n+1) => M) =
      ∫ U, (Torus.gauge β U:ℂ) * F U ∂prior N := by
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  exact congrArg ((Torus.gauge β U:ℂ) * ·) (a.identity U)

#print axioms factor
#print axioms plain

end Track
end YMCS.Torus.WilsonLoop.Time
