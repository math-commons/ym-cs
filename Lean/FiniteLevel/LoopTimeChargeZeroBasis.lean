import LoopTimeChargeZeroSpan
/-!
# An explicit complete orthonormal system and evolution at level zero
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
variable [f.NeBot] (h : G.HasLimit f 0 S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem level_zero_basis (i : ℕ) :
    Orthonormal ℂ (modeVector A i) ∧
      Dense (Submodule.span ℂ (Set.range (modeVector A i)) : Set E) := by
  have g := v.finer h.grows
  have d := v.larger h.grows
  refine ⟨⟨?_,?_⟩,mode_dense A h a v i⟩
  · intro n
    induction n with
    | zero => rw [mode_zero,A.vacuum_unit]
    | succ n ih =>
      have y := norm_stabilizes A h (a i) g d (Nat.zero_le n)
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp y).trans ih
  intro m n z
  rcases z.lt_or_gt with r|r
  · exact mode_orthogonal A h (a i) g d (by omega)
  rw [← inner_conj_symm,mode_orthogonal A h (a i) g d (by omega),map_zero]

theorem level_zero_flow (i : ℕ) {t : ℝ≥0} (p : 0 < t) (m : ℕ) :
    A.flow.T t (modeVector A i m) = if m = 0 then A.vacuum else 0 := by
  split
  · rename_i y
    rw [y,mode_zero,A.fixed]
  rename_i y
  rw [mode_scale,map_smul,killed A h (a i) (v.finer h.grows) (v.larger h.grows)
    (by omega) p,smul_zero]

end Charge

#print axioms Charge.level_zero_basis
#print axioms Charge.level_zero_flow

end YMCS.Torus.WilsonLoop.Time
