import BeamSpectator
/-!
# One limiting array for all matched endpoint times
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

open scoped Kronecker

def Approximated (p : Bool) (C : Aux.T n → ℂ) : Prop :=
  ∃ W : ℕ → Aux.T n → ℂ, (∀ j, Series p (W j)) ∧
    ∀ t, Tendsto (fun j => W j t) atTop (𝓝 (C t))

lemma approximate {H : Field N → ℂ} (a : 0 ≤ β) (z : Representation e F ρ M)
    (l : ∀ g, Commute V (ρ g)) (r : ∀ g, Commute Vᴴ (ρ g)) (w : Realizes e H) :
    Approximated p (fun t =>
      ∫ U, (Torus.gauge β U:ℂ) * (Track.full e ρ (markedSteps V p t M) U * H U) ∂prior N) := by
  obtain ⟨I,i,d,σ,A,b⟩ := w
  let Y := V ⊗ₖ (1:Mat I)
  let D (x) := M x ⊗ₖ A x
  let R (g) := ρ g ⊗ₖ σ g
  have u (g) : Commute Y (R g) := larger_commute (l g) _
  have v (g) : Commute Yᴴ (R g) := by
    rw [show Yᴴ = Vᴴ ⊗ₖ (1:Mat I) by simp [Y,conjTranspose_kronecker]]
    exact larger_commute (r g) _
  refine ⟨fun j t => short e β j R (markedSteps Y p t D),
    fun j => cutoff e p a j (z.tensor b) u v,fun t => ?_⟩
  have h := Track.limit e a (z.tensor b).rotation (marked_cont Y p t (z.tensor b).continuous)
  simp only [sumPrior,Y,put_tensor e p b] at h
  exact h

#print axioms approximate

end Beam
end YMCS.Torus.WilsonLoop.Time
