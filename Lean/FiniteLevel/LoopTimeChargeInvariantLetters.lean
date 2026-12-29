import LoopTimeChargeAlphabet
/-!
# Invariance for the low normalized characters implies invariance for all polynomial blocks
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

theorem invariant_letters (i : ℕ) (V : Submodule ℂ (Active A))
    (u : ∀ m : Fin (2*k), ∀ y ∈ V, letter A i m y ∈ V) (y : Active A) (p : y ∈ V)
    (P : Polynomial ℂ) : compressed A i P y ∈ V := by
  have b : compressed A i P ∈ LinearMap.range (compressed A i) := ⟨_,rfl⟩
  rw [operator_range A h a v] at b
  generalize compressed A i P = T at b ⊢
  induction b using Submodule.span_induction with
  | zero => exact V.zero_mem
  | add B C _ _ g r => exact V.add_mem g r
  | smul c B _ g => exact V.smul_mem c g
  | mem B q =>
    obtain ⟨⟨m,l⟩,rfl⟩ := q
    cases m with
    | zero =>
      simp only [Nat.cast_zero,Chebyshev.U_zero,compressed_one]
      exact p
    | succ m =>
      have d : ((↑(m+1:ℕ):ℂ)+1) ≠ 0 := by exact_mod_cast (show m+1+1 ≠ 0 by omega)
      have z := u ⟨m,by omega⟩ y p
      rw [letter,wilsonPoly,← smul_eq_C_mul,map_smul,_root_.smul_apply] at z
      exact (V.smul_mem_iff (inv_ne_zero d)).mp z

end Charge

#print axioms Charge.invariant_letters

end YMCS.Torus.WilsonLoop.Time
