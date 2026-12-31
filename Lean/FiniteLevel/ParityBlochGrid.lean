import ParityBlochHop
/-!
# Momentum transfer on the finite character group

A move by k takes p to r. The two vertices then select Fourier
coefficients at k and its inverse. The common twist cancels.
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

def tones (L : ℕ+) : Grid L ≃ Cells.Mode (cube L) :=
  Equiv.ofBijective charOf (enumerate L)

def moveBy (p : Grid L) : Equiv.Perm (Grid L) :=
  ((tones L).trans (Equiv.addLeft (charOf p))).trans (tones L).symm

def opposite (L : ℕ+) : Equiv.Perm (Grid L) :=
  ((tones L).trans (Equiv.neg _)).trans (tones L).symm

lemma move_char (p k : Grid L) : charOf (moveBy p k) = charOf p + charOf k :=
  (tones L).apply_symm_apply (charOf p + charOf k)

lemma opposite_char (k : Grid L) : charOf (opposite L k) = -charOf k :=
  (tones L).apply_symm_apply (-charOf k)

lemma return_move (p k : Grid L) : moveBy (moveBy p k) (opposite L k) = p := by
  apply (enumerate L).injective
  rw [move_char,move_char,opposite_char,add_neg_cancel_right]

lemma opposite_eval (k : Grid L) (x : Point L) :
    charOf (opposite L k) x = conj (charOf k x) := by
  rw [opposite_char,Cells.inv_char]
  rfl

lemma cut_mode (p r k : Grid L) :
    coeff p r (fun x => charOf k (-x)) = if moveBy p k = r then 1 else 0 := by
  rw [← coeff_unit,coeff_periodic,coeff_periodic,move_char]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [AddChar.add_apply]
  ring

def synthesize (a : Grid L → ℂ) (x : Point L) := ∑ k, charOf k (-x) * a k

theorem select (a : Grid L → ℂ) (p k : Grid L) :
    coeff p (moveBy p k) (synthesize a) = a k := by
  have e (r : Grid L) :
      coeff p r (synthesize a) = ∑ j, coeff p r (fun x => charOf j (-x)) * a j := by
    simp only [coeff_periodic,synthesize,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  simp only [cut_mode,Equiv.apply_eq_iff_eq,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_univ,ite_true]

theorem select_return (a : Grid L → ℂ) (p k : Grid L) :
    coeff (moveBy p k) p (synthesize a) = a (opposite L k) := by
  have h := select a (moveBy p k) (opposite L k)
  rw [return_move] at h
  exact h

#print axioms return_move
#print axioms select
#print axioms select_return
end YMCS.Curvature.Block.Wilson.Bloch
end
