import PeakLocalChoice
/-!
# A finite color mean and its sup and mean-square bounds
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

def bary (f : α → Colour.Triple) := (Fintype.card α:ℝ)⁻¹ • ∑ a, f a

lemma bary_const [Nonempty α] (v : Colour.Triple) :
    bary (fun _ : α => v) = v := by
  have hp : (Fintype.card α:ℝ) ≠ 0 := by positivity
  simp [bary,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hp]

lemma bary_sub (f g : α → Colour.Triple) :
    bary (fun a => f a - g a) = bary f - bary g := by
  rw [bary,bary,bary,sum_sub_distrib,smul_sub]

theorem bary_le [Nonempty α] (f : α → Colour.Triple) (a : ∀ i, ‖f i‖ ≤ b) : ‖bary f‖ ≤ b := by
  have hp : (0:ℝ) < Fintype.card α := by positivity
  rw [bary,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => a i)).trans_eq
    (by simp [nsmul_eq_mul]))

theorem bary_sq [Nonempty α] (f : α → Colour.Triple) :
    (Fintype.card α:ℝ)*‖bary f‖^2 ≤ ∑ i, ‖f i‖^2 := by
  have hp : (0:ℝ) < Fintype.card α := by positivity
  have e := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ f) 2).trans
    sq_sum_le_card_mul_sum_sq
  rw [card_univ] at e
  rw [bary,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_pow]
  field_simp
  exact e

#print axioms bary_sq
#print axioms bary_le

end YMCS.Peak.Lattice
