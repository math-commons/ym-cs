import BeamPoly
import TrackOpTensor
/-!
# Take the cutoff limit with arbitrary spectator representations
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

open Charge.Aux
open scoped Kronecker
variable {σ : Line N → Mat I} {A : Links N → Mat I}
    {H : Field N → ℂ}

variable [DecidableEq I]

lemma put_tensor (a : Representation e H σ A) (t : Aux.T n) (U : Field N) :
    Track.full e (fun g => ρ g ⊗ₖ σ g)
      (markedSteps (V ⊗ₖ (1:Mat I)) p t (fun x => M x ⊗ₖ A x)) U =
      Track.full e ρ (markedSteps V p t M) U * H U := by
  have w : (1:Mat J) ⊗ₖ (1:Mat I) = 1 := one_kronecker_one
  have h := factor_op e (L:=before p (0:Aux.T n) V) (R:=after p 0 t V Vᴴ)
    (B:=fun _ => M) (ρ:=ρ) a U
  have y (S T : Mat J) : (S*T) ⊗ₖ (1:Mat I) = (S ⊗ₖ (1:Mat I)) * (T ⊗ₖ (1:Mat I)) :=
    inflate_times S T
  simp only [before_map _ _ _ (fun C => C ⊗ₖ (1:Mat I)) w,
    after_map _ _ _ _ (fun C => C ⊗ₖ (1:Mat I)) w y] at h
  unfold markedSteps
  rw [conjTranspose_kronecker,conjTranspose_one]
  exact h

#print axioms put_tensor

end Beam
end YMCS.Torus.WilsonLoop.Time
