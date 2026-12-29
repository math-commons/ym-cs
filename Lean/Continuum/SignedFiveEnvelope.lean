import SignedFiveSpectralTrace
/-! Keep every nested spectral cut available while the product is extended. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {D : Cut.Frame T} {h : ℝ}

def Reserved (D : Cut.Frame T) (A : Mat I) (h : ℝ) (m : ℕ) : Prop :=
  0 ≤ h ∧ ∀ (U V : Mat I) (t : ℝ),
    ‖(A * U * level D t * V).trace‖ ≤ h * ‖U‖ * ‖V‖ * sectionWeight D m t

lemma reserve_one (D : Cut.Frame T) : Reserved D 1 1 0 := by
  refine ⟨zero_le_one,fun U V t => ?_⟩
  rw [Matrix.one_mul,one_mul,trace_mul_comm _ V,← Matrix.mul_assoc]
  have n (i : I) : 0 ≤ upperMask D.e t i := by unfold upperMask; split <;> simp
  have e : sectionWeight D 0 t = ∑ i, upperMask D.e t i := by
    simp only [sectionWeight,pow_zero,one_mul]
  rw [e,mul_comm ‖U‖ ‖V‖]
  exact (spectral_cost D _ n (V*U)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le V U) (sum_nonneg fun i _ => n i))

lemma Reserved.mark (p : Reserved D A h m) (B : Mat I) :
    Reserved D (A * B) (h*‖B‖) m := by
  refine ⟨mul_nonneg p.1 (norm_nonneg _),fun U V t => ?_⟩
  rw [Matrix.mul_assoc A B U,mul_assoc h ‖B‖ ‖U‖]
  exact (p.2 (B*U) V t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_mul_le _ _) p.1)
      (norm_nonneg _)) (section_nn _ _ _))

lemma matrix_one_small : ‖(1 : Mat I)‖ ≤ 1 := by
  cases isEmpty_or_nonempty I with
  | inl x => rw [Subsingleton.elim (1 : Mat I) 0,norm_zero]; exact zero_le_one
  | inr x => exact (norm_one (α:=Mat I)).le

lemma Reserved.finish (p : Reserved D A h m) : ‖A.trace‖ ≤ h * (T^m).trace.re := by
  have b := p.2 1 1 (-1)
  rw [level_full,section_whole,Matrix.mul_one,Matrix.mul_one,Matrix.mul_one] at b
  refine b.trans (mul_le_mul_of_nonneg_right ?_ ((section_whole D m) ▸ section_nn D m (-1)))
  have n : ‖(1 : Mat I)‖ ≤ 1 := matrix_one_small
  exact (mul_le_of_le_one_right (mul_nonneg p.1 (norm_nonneg _)) n).trans
    (mul_le_of_le_one_right p.1 n)

end YMCS.Marked.Shell.LocalPhase
end
