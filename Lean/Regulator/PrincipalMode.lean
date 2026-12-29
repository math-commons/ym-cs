import WilsonOrbit

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


open Real

/-- A half-open alias chart. Its end depends on the sign of the
folded frequency. This handles the Nyquist frequency for both
parities and avoids any appeal to a continuum extension. -/
def slots (l : ℕ+) (y : ℝ) : Finset ℤ :=
  let r := ⌊(l.val * π - y) / (2*π)⌋
  Ioc (r-l.val) r

lemma card_slots (l : ℕ+) (y : ℝ) : #(slots l y) = l.val := by
  simp [slots,Int.card_Ioc]

lemma in_slots (l : ℕ+) (y : ℝ) (m : ℤ)
    (a : -(l.val:ℝ)*π < y + 2*π*m) (b : y + 2*π*m ≤ l.val*π) :
    m ∈ slots l y := by
  have hp := mul_pos (show (0:ℝ) < 2 by norm_num) pi_pos
  rw [slots,mem_Ioc,sub_lt_iff_lt_add,Int.floor_lt,Int.le_floor,div_lt_iff₀ hp,le_div_iff₀ hp]
  push_cast
  constructor <;> linarith

lemma zero_slot (l : ℕ+) (q : Mode M) (i : Axis) : (0:ℤ) ∈ slots l (freq q i) := by
  have a : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  have b := mul_le_mul_of_nonneg_right a pi_pos.le
  apply in_slots <;> simp only [Int.cast_zero,mul_zero,add_zero,freq]
  · linarith [Complex.neg_pi_lt_arg (q (Prediction.d M i))]
  · linarith [Complex.arg_le_pi (q (Prediction.d M i))]

theorem full_fiber (l : ℕ+) (q : Mode M) :
    (fiber l q).image (label l M) =
      slots l (freq q 0) ×ˢ slots l (freq q 1) ×ˢ slots l (freq q 2) := by
  apply eq_of_subset_of_card_le
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have h (i : Axis) : IntervalSymbol.idx (label l M p) i ∈ slots l (freq q i) := by
      have e := equation (l := l) (M := M) p i
      rw [(mem_filter.mp hp).2] at e
      have hn : (0:ℝ) < l.val := by exact_mod_cast l.property
      apply in_slots <;> rw [← e]
      · rw [neg_mul,← mul_neg]
        exact mul_lt_mul_of_pos_left (Complex.neg_pi_lt_arg _) hn
      · exact mul_le_mul_of_nonneg_left (Complex.arg_le_pi _) hn.le
    exact mem_product.mpr ⟨h 0,mem_product.mpr ⟨h 1,h 2⟩⟩
  · rw [card_image_of_injOn (distinct l q),fiber_card,card_product,card_product,
      card_slots,card_slots,card_slots]
    exact le_of_eq (by ring)

theorem principal_mode (l : ℕ+) (q : Mode M) :
    ∃ p ∈ fiber l q, ∀ i, (l.val:ℝ) * |freq p i| ≤ π := by
  have e : ((0,0,0):Aliases.Index) ∈ (fiber l q).image (label l M) := by
    rw [full_fiber]
    exact mem_product.mpr ⟨zero_slot _ _ _,mem_product.mpr ⟨zero_slot _ _ _,zero_slot _ _ _⟩⟩
  obtain ⟨p,hp,he⟩ := mem_image.mp e
  refine ⟨p,hp,fun i => ?_⟩
  have h := equation (l := l) (M := M) p i
  rw [he,show IntervalSymbol.idx (0,0,0) i = 0 by fin_cases i <;> rfl,
    Int.cast_zero,mul_zero,add_zero] at h
  rw [← abs_of_nonneg (Nat.cast_nonneg l.val : (0:ℝ) ≤ l.val),← abs_mul,h]
  exact Complex.abs_arg_le_pi _

end
end YMCS.Torus.Schur
