import ForwardOnly
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open YMCS.TreeQuotient (segment rev)

lemma compact_unit (u : SU) : ‖u.val‖ = 1 := CStarRing.norm_coe_unitary (asUnitary u)

/-- Radial projection or the literal straight segment fallback.
The bound has no lower threshold on the length of the mean. -/
theorem project_or_straight (m : Block) (u v : SU)
    (s : v.val = Prediction.choose m u.val) :
    op.d v u ≤ 2*‖m-u.val‖ := by
  unfold Prediction.choose at s
  split at s
  next h =>
    let a := Prediction.size m
    have p : 0 < a := by unfold a; linarith
    have e : m = a • v.val := by
      rw [s,← Complex.coe_smul]
      exact (smul_inv_smul₀ (by exact_mod_cast p.ne' : (a:ℂ) ≠ 0) _).symm
    have t : ‖m‖ = a := by
      rw [e,norm_smul,compact_unit,mul_one,Real.norm_eq_abs,abs_of_pos p]
    have k : ‖v.val-m‖ ≤ ‖m-u.val‖ := by
      have d : m-v.val = (a-1) • v.val := by rw [e,sub_smul,one_smul]
      rw [norm_sub_rev,d,norm_smul,compact_unit,mul_one,Real.norm_eq_abs]
      have g := abs_norm_sub_norm_le m u.val
      rwa [t,compact_unit] at g
    exact (norm_sub_le_norm_sub_add_norm_sub v.val m u.val).trans
      (by linarith only [k])
  next =>
    rw [Subtype.ext s,op.zero]
    positivity

theorem average_straight {J : Type} [Fintype J] [Nonempty J]
    (u : SU) (f : J → SU) (h : ∀ j, op.d (f j) u ≤ r) :
    ‖Prediction.avg (fun _ => (Fintype.card J:ℂ)⁻¹) (fun j => (f j).val)-u.val‖ ≤ r := by
  let c := (Fintype.card J:ℂ)⁻¹
  have d : (Fintype.card J:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have eq : Prediction.avg (fun _ => c) (fun j => (f j).val) - u.val =
      ∑ j, c • ((f j).val-u.val) := by
    ext i j
    simp only [Prediction.avg,Matrix.sub_apply,Matrix.of_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,sum_const,card_univ,
      nsmul_eq_mul,← mul_assoc,c,mul_inv_cancel₀ d,one_mul]
  rw [eq]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ : J, ‖c‖*r)
    (sum_le_sum (fun j _ => ?_)) ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  · rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    simp [c]

end
end YMCS.Torus.Vacuum.Forest
