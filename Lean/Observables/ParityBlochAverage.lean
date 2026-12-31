import ParityBlochExchange
/-!
# Real Fourier projection and averaging the exchanged response
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Bloch
open YMCS.Torus YMCS.Terminal.Band
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier hiding Color
variable {L : ℕ+}

def pairModes (f : Grid L → ℂ) (k : Grid L) :=
  (f k + conj (f (opposite L k))) / 2

lemma weight_real (L : ℕ+) : conj (weight L) = weight L := by
  simp [weight]

lemma axial_reverse (f : Grid L → ℂ) (n : ℕ) :
    axialValue (fun k => conj (f (opposite L k))) n = axialValue f n := by
  unfold axialValue
  conv_rhs =>
    rw [← Complex.conj_re,← Equiv.sum_comp (opposite L)
      (fun k => weight L * Fourier.phase L k.2.2 ^ n * f k)]
  have h (k : Grid L) :
      Fourier.phase L (opposite L k).2.2 = conj (Fourier.phase L k.2.2) := phase_opposite k 2
  simp only [map_sum,map_mul,map_pow,h,starRingEnd_self_apply,weight_real]

theorem axial_pair (f : Grid L → ℂ) (n : ℕ) : axialValue (pairModes f) n = axialValue f n := by
  have h := axial_reverse f n
  unfold axialValue at *
  simp only [pairModes,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,
    Complex.add_re,Complex.div_ofNat_re]
  linarith

theorem paired_symbol (k : Grid L) :
    pairModes responseSymbol k = weight L * ∑ p, reduced k (q p) (q (moveBy p k)) := by
  have s := sum_move k (fun p => contracted (opposite L k) (q p) (q (moveBy p (opposite L k))))
  simp only [return_move] at s
  rw [pairModes,contract_sum,contract_sum,← s,map_mul,weight_real,map_sum,← mul_add,
    ← sum_add_distrib,mul_div_assoc,sum_div]
  congr 1
  exact sum_congr rfl fun p _ => (move_tied p k).exchange

#print axioms axial_pair
#print axioms paired_symbol
end YMCS.Curvature.Block.Wilson.Bloch
end
