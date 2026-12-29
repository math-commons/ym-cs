import LoopStepIsolated
/-!
# Exact orthogonal isometric copies of all propagating states at every positive label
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
theorem paired (u : Haar A i) (m n : ℕ) (x y : Transfer.support A.flow) :
    ⟪modeOp A i m x,modeOp A i n y⟫_ℂ = if m=n then ⟪x,y⟫_ℂ else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rw [op_zero,if_pos rfl]; rfl
    | succ n =>
      rw [op_zero,if_neg (Nat.succ_ne_zero n).symm,← inner_conj_symm]
      exact (congrArg (starRingEnd ℂ) ((Submodule.mem_orthogonal _ _).mp x.property _
        (u.contact n y))).trans (map_zero _)
  | succ m ih =>
    cases n with
    | zero =>
      rw [op_zero,if_neg (Nat.succ_ne_zero m)]
      exact (Submodule.mem_orthogonal _ _).mp y.property _ (u.contact m x)
    | succ n =>
      have z := (Submodule.mem_orthogonal _ _).mp x.property _ (u.contact (m+n+1) y)
      have q : ⟪(x:E),modeOp A i (m+n+2) y⟫_ℂ = 0 := by
        rw [← inner_conj_symm,z,map_zero]
      have t (s : ℕ) : ContinuousLinearMap.adjoint (modeOp A i s) = modeOp A i s :=
        mode_adjoint A i s
      rw [← ContinuousLinearMap.adjoint_inner_right,t,← mul_apply_eq_comp,op_fusion,
        _root_.add_apply,inner_add_right,q,add_zero]
      simp only [Nat.succ.injEq]
      rw [← ih,← ContinuousLinearMap.adjoint_inner_right (modeOp A i m),t]
      rfl

theorem norm_mode (u : Haar A i) (n : ℕ) (x : Transfer.support A.flow) :
    ‖modeOp A i n x‖ = ‖x‖ := by
  have q := congrArg Complex.re (u.paired n n x x)
  rw [if_pos rfl] at q
  simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq] at q
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp q

def image (u : Haar A i) (n : ℕ) : Transfer.support A.flow →ₗᵢ[ℂ] Transfer.contact A.flow where
  toLinearMap :=
    ((modeOp A i (n+1)).toLinearMap.comp (Transfer.support A.flow).subtype).codRestrict
      _ (u.contact n)
  norm_map' x := u.norm_mode _ x

theorem disjoint (u : Haar A i) {m n : ℕ} (p : m ≠ n) (x y : Transfer.support A.flow) :
    ⟪u.image m x,u.image n y⟫_ℂ = 0 :=
  (u.paired (m+1) (n+1) x y).trans (if_neg (by omega))

end Haar

end Step

#print axioms Step.Haar.paired
#print axioms Step.Haar.norm_mode
#print axioms Step.Haar.image
#print axioms Step.Haar.disjoint

end YMCS.Torus.WilsonLoop.Time
