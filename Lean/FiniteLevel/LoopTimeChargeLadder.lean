import LoopTimeChargeBands
/-!
# A countably infinite independent family inside the killed subspace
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
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer
variable [f.NeBot]
variable (h : G.HasLimit f k S) (a : Winds G f i) (v : Tendsto G.beta f atTop)
include h a v

variable (e : Tendsto (lengthOverBeta G) f atTop)
include e

omit h a v e [f.NeBot] in
lemma spaced {n r : ℕ} (k : ℕ) (u : n < r) :
    (n+1)*(2*k+1) + 2*k < (r+1)*(2*k+1) := by
  have y := Nat.mul_le_mul_right (2*k+1) (show n+2 ≤ r+1 by omega)
  rw [Nat.succ_mul (n+1)] at y
  omega

theorem independent_modes : ∃ w : ℕ → contact A.flow,
    (∀ r, (w r:E) = modeVector A i ((r+1)*(2*k+1))) ∧ LinearIndependent ℂ w := by
  have l (r : ℕ) : 2*k < (r+1)*(2*k+1) := by
    rw [Nat.succ_mul r]
    omega
  let w (r : ℕ) : contact A.flow := ⟨_,mode_killed A h a v e (l r)⟩
  refine ⟨w,fun _ => rfl,linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_⟩
  · intro r z
    have u : modeVector A i ((r+1)*(2*k+1)) = 0 := congrArg Subtype.val z
    have q := mode_floor A h a ((r+1)*(2*k+1))
    norm_num [u] at q
  intro r s y
  rcases y.lt_or_gt with z|z
  · exact mode_orthogonal A h a v e (spaced k z)
  rw [← inner_conj_symm,show ⟪w s,w r⟫_ℂ = 0 from mode_orthogonal A h a v e (spaced k z),map_zero]

theorem infinite_expanding : ¬FiniteDimensional ℂ (contact A.flow) := by
  obtain ⟨w,_,u⟩ := independent_modes A h a v e
  intro r
  exact Module.Finite.not_linearIndependent_of_infinite w u

end Charge

#print axioms Charge.spaced
#print axioms Charge.independent_modes
#print axioms Charge.infinite_expanding

end YMCS.Torus.WilsonLoop.Time
