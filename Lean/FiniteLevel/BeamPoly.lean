import BeamTransfer
import TrackGauge
/-!
# The positive pair representation for a polynomial face action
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

def Series (p : Bool) (C : Aux.T n → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A V : Mat I), A.PosSemidef ∧
    ∀ t, C t = pair A V Vᴴ (delay p t) (n+1-delay p t)

lemma cutoff (a : 0 ≤ β) (j : ℕ) (z : Representation e F ρ M)
    (l : ∀ g, Commute V (ρ g)) (r : ∀ g, Commute Vᴴ (ρ g)) :
    Series p (fun t => short e β j ρ (markedSteps V p t M)) := by
  obtain ⟨I,i,φ,u,d⟩ := bond_expansion (E:=Edge N) a j
  obtain ⟨A,b,h⟩ := represent (n:=n) (upright N) z.rotation (rotate_continuous src dst)
    u (Bridge.rotate_mul _ _) (bond_rotate _ _ β j) d (bond_continuous β j) (sides N)
    (weighted_cont β j z.continuous) l r p (weighted_pos a j z.positive)
  refine ⟨I × J,inferInstance,inferInstance,A,repeatMat I V,b,?_⟩
  intro t
  dsimp only
  rw [slice_eq e β j z.rotation (marked_cont V p t z.continuous)]
  have w (i) : Track.weighted β j (markedSteps V p t M i) = markedSteps V p t (Track.weighted β j M) i := by
    funext X
    simp only [Track.weighted,markedSteps,mul_smul_comm,smul_mul_assoc]
  simp_rw [w]
  exact h t

#print axioms cutoff

end Beam
end YMCS.Torus.WilsonLoop.Time
