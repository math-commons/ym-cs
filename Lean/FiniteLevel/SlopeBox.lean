import SlopeDegree
/-!
# Integrability of the differentiated Wilson bubble on the Brillouin cube
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


open MeasureTheory Real

def box : Set Triple := Set.Icc (fun _ => -π) (fun _ => π)
def measureBox := (MeasureTheory.volume : Measure Triple).restrict box

lemma prop_c : Continuous prop := by
  have m : Continuous (fun q => (mag (even q) (sine q):ℂ)) := by
    unfold mag even sine
    fun_prop
  have r : Continuous (fun q => rep (even q) (-sine q)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [rep,even] <;> dsimp <;> unfold sine <;> fun_prop
  exact (m.inv₀ (fun q => Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le
      (gap q)).ne')).smul r

lemma vertex_c (i : Fin 3) : Continuous (fun q => vertex q i) := by
  simp_rw [link]
  fun_prop

lemma point_c (i k j : Fin 3) : Continuous (fun q => point q i k j) := by
  let X (a : Fin 3) (q) := maurer (even q) (sine q) (cosine q) a
  have f (a) : Continuous (X a) := prop_c.matrix_mul (vertex_c a)
  have d : (fun q => point q i k j) = fun q => (-2:ℂ) * (X i q * X k q * X j q).trace :=
    funext fun q => (bubble_d q i k j).deriv
  rw [d]
  exact continuous_const.mul (((f i).matrix_mul (f k)).matrix_mul (f j)).matrix_trace

lemma point_mem (i k j : Fin 3) : Integrable (fun q => point q i k j) measureBox :=
  (point_c i k j).continuousOn.integrableOn_compact (μ:=MeasureTheory.volume)
    (show IsCompact box from isCompact_Icc)

theorem physical (d : ∫ q, radial q ∂measureBox = -2 * π^2)
    (T : Tensor) (h : Transverse T)
    (e : ∀ i k j, i ≠ k → k ≠ j → i ≠ j → T i k j = band measureBox i k j / factor) :
    T 0 1 2 = 1 / (π:ℂ) := first_order point_mem d T h e

#print axioms prop_c
#print axioms vertex_c
#print axioms point_c
#print axioms point_mem
#print axioms physical

end YMCS.Terminal.Band
