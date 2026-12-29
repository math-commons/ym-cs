import LoopStepBasis
/-!
# A single isolated Wilson label has rank-one transfer at every positive physical time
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

namespace Step
open Reference Vacuum.Forest

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
open Charge Transfer
variable {S : Grid.Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model S E} {i : ℕ}

namespace Haar
theorem single_flow (u : Haar A i) (a : ∀ j, A.M j = A.M i)
    {t : ℝ≥0} (p : 0 < t) (x : E) :
    A.flow.T t x = ⟪A.vacuum,x⟫_ℂ • A.vacuum := by
  suffices A.flow.T t = (innerSL ℂ A.vacuum).smulRight A.vacuum from
    DFunLike.congr_fun this x
  apply ContinuousLinearMap.ext_on (u.total a)
  rintro _ ⟨n,rfl⟩
  rw [u.diagonal p]
  change _ = ⟪A.vacuum,modeVector A i n⟫_ℂ • A.vacuum
  cases n with
  | zero =>
    rw [if_pos rfl,mode_zero,inner_self_eq_norm_sq_to_K,A.vacuum_unit]
    simp
  | succ n =>
    have q : ⟪A.vacuum,modeVector A i (n+1)⟫_ℂ = 0 := by
      rw [← mode_zero A i]
      exact u.orthonormal.2 (Nat.succ_ne_zero n).symm
    rw [if_neg (Nat.succ_ne_zero n),q,zero_smul]

end Haar

variable {I : Type} {G : Grid I} {f : Filter I} [f.NeBot] {k : ℕ}
theorem duplicates (h : G.HasLimit f k S) (A : Model S E) {j : ℕ}
    (eq : ∀ᶠ x in f, G.loops x j = G.loops x i) : A.M j = A.M i := by
  apply ContinuousLinearMap.ext_on A.basis.total
  rintro _ ⟨y,rfl⟩
  apply A.basis.ext
  intro x
  rw [← inner_conj_symm,← inner_conj_symm _ (A.state x)]
  have q := tendsto_nhds_unique_of_eventuallyEq
    (middle_limit A h j x y X) (middle_limit A h i x y X)
    (show middleSample G k j x y X =ᶠ[f] middleSample G k i x y X by
      filter_upwards [eq] with r b
      rw [middleSample,middleSample,b])
  simp only [operator,aeval_X] at q
  exact congrArg _ q

theorem Isolated.representation (u : Isolated G f k i) (h : G.HasLimit f k S)
    (A : Model S E) (eq : ∀ j, ∀ᶠ x in f, G.loops x j = G.loops x i) :
    Orthonormal ℂ (modeVector A i) ∧ Dense (Haar.orbit A i : Set E) ∧
    ∀ t : ℝ≥0, 0 < t → ∀ x : E, A.flow.T t x = ⟪A.vacuum,x⟫_ℂ • A.vacuum := by
  have v := u.haar h A
  have w (j : ℕ) := duplicates h A (eq j)
  exact ⟨v.orthonormal,v.total w,fun _ p => v.single_flow w p⟩

end Step

#print axioms Step.Haar.single_flow
#print axioms Step.duplicates
#print axioms Step.Isolated.representation

end YMCS.Torus.WilsonLoop.Time
