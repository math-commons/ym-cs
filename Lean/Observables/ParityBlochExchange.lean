import ParityBlochWindows
/-!
# Exchange of the two momenta removes the symmetric spin part

The axial Fourier reading takes the real part. Pairing opposite
transfer modes is therefore exact. It cancels one inverse Laplacian
in the mixed response, including the zero mode by total division.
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

def contracted (k : Grid L) (p r : Triple) :=
  Complex.I * ∑ i, ∑ j, tensor k i j * multiplier p r i j

lemma leaves_sum (p r : Triple) :
    (∑ i, ∑ j, xLeaf p r i * yLeaf p r j * spinPair p r i j) = mixedSpin p r := by
  simp [Fin.sum_univ_three,mixedSpin,xLeaf,yLeaf]
  ring

lemma tied.contract {k : Grid L} {p r : Triple} (h : tied p r k) :
    contracted k p r = Complex.I * ((2 * frame p r / stiffness k ^ 2 * mixedSpin p r : ℝ):ℂ) := by
  simp only [contracted,h.term,← Complex.ofReal_sum,← mul_sum,leaves_sum]

def reduced (k : Grid L) (p r : Triple) :=
  -Complex.I * ((frame p r * density p r * chord p r 2 / stiffness k : ℝ):ℂ)

lemma tied.reverse {k : Grid L} {p r : Triple} (h : tied p r k) : tied r p (opposite L k) := by
  intro i
  rw [phase_opposite,← h,cis_conj,neg_sub]

theorem tied.exchange {k : Grid L} {p r : Triple} (h : tied p r k) :
    (contracted k p r + conj (contracted (opposite L k) r p)) / 2 = reduced k p r := by
  have g : 2 * frame p r / stiffness k ^ 2 * mixedSpin p r -
      2 * frame p r / stiffness k ^ 2 * mixedSpin r p =
        -2 * (frame p r * density p r * chord p r 2 / stiffness k) := by
    rw [← mul_sub,mixed_skew,← h.stiff]
    by_cases e : stiffness k = 0
    · simp [e]
    field_simp
  rw [h.contract,h.reverse.contract,stiff_opposite,frame_swap p r,map_mul,
    Complex.conj_I,Complex.conj_ofReal,neg_mul,← sub_eq_add_neg,← mul_sub,
    ← Complex.ofReal_sub,g,reduced]
  push_cast
  ring

lemma move_comm (p k : Grid L) : moveBy p k = moveBy k p := by
  apply (enumerate L).injective
  rw [move_char,move_char,add_comm]

lemma sum_move (k : Grid L) (f : Grid L → ℂ) :
    (∑ p, f (moveBy p k)) = ∑ p, f p := by
  rw [← Equiv.sum_comp (moveBy k) f]
  exact sum_congr rfl fun p _ => by rw [move_comm p k]

theorem contract_sum (k : Grid L) :
    responseSymbol k = weight L * ∑ p, contracted k (q p) (q (moveBy p k)) := by
  simp only [responseSymbol,entry,contracted,mul_sum]
  rw [sum_comm (f:=fun p i => ∑ j, weight L * (Complex.I *
    (tensor k i j * multiplier (q p) (q (moveBy p k)) i j)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (f:=fun p j => weight L * (Complex.I *
    (tensor k i j * multiplier (q p) (q (moveBy p k)) i j)))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms tied.contract
#print axioms tied.exchange
#print axioms contract_sum
end YMCS.Curvature.Block.Wilson.Bloch
end
