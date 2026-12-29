import LoopTimeChargeImageFloor
/-!
# Infinitely many pairwise orthogonal embeddings of the active winding sector into contact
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
variable [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem orthogonal_images (i : ℕ) :
    ∃ R : ℕ → Transfer.support A.flow →L[ℂ] contact A.flow,
      (∀ r x, (R r x:E) = modeOp A i ((r+1)*(2*k+1)) x) ∧
      (∀ r x, ‖x‖^2 ≤ 2 * ‖R r x‖^2) ∧
      ∀ r s : ℕ, r < s → ∀ x y, ⟪R r x,R s y⟫_ℂ = 0 := by
  have l (r : ℕ) : 2*k < (r+1)*(2*k+1) := by
    rw [Nat.succ_mul r]
    omega
  let R (r : ℕ) : Transfer.support A.flow →L[ℂ] contact A.flow :=
    ((modeOp A i ((r+1)*(2*k+1))).comp (Transfer.support A.flow).subtypeL).codRestrict
      _ (mode_into_contact A h a v i (l r))
  refine ⟨R,fun _ _ => rfl,fun r x => ?_,fun r s b x y => ?_⟩
  · exact image_floor A h a v i (m:=((r+1)*(2*k+1))) (by have := l r;omega) x
  exact band_pair A h a v i (spaced k b) x y

end Charge

#print axioms Charge.orthogonal_images

end YMCS.Torus.WilsonLoop.Time
