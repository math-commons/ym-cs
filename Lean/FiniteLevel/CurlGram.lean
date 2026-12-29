import CurlLeaves
/-!
# Explicit transverse curl rows and their Gram products on three link directions
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

abbrev Row := Fin 3 → ℂ

def gradient (N i j k : ℕ) : Row := ![slope N i,slope N j,slope N k]
def rowX (N _i j k : ℕ) : Row :=
    ![0,-(avg N j * avg N k * slope N k),avg N j * avg N k * slope N j]
def rowY (N i _j k : ℕ) : Row :=
    ![avg N i * avg N k * slope N k,0,-(avg N i * avg N k * slope N i)]

def dot (v u : Row) := ∑ a, v a * u a
def gram (v u : Row) := ∑ a, v a * conj (u a)

lemma rowX_null (N i j k : ℕ) : dot (rowX N i j k) (gradient N i j k) = 0 := by
  simp [dot,gradient,rowX,Fin.sum_univ_three]
  ring

lemma rowY_null (N i j k : ℕ) : dot (rowY N i j k) (gradient N i j k) = 0 := by
  simp [dot,gradient,rowY,Fin.sum_univ_three]
  ring

lemma gram_swap (v u : Row) : gram u v = conj (gram v u) := by
  simp only [gram,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun a _ => mul_comm _ _

def denom (N i j k : ℕ) := omega N i + omega N j + omega N k

lemma gram_gradient (N i j k : ℕ) :
    gram (gradient N i j k) (gradient N i j k) = (denom N i j k:ℂ) := by
  simp [gram,gradient,Fin.sum_univ_three,slope_sq,denom]

lemma gram_xx (N i j k : ℕ) : gram (rowX N i j k) (rowX N i j k) =
    (filterAt N j:ℂ) * filterAt N k * (omega N j + (omega N k:ℂ)) := by
  rw [← avg_sq,← avg_sq,← slope_sq,← slope_sq]
  simp [gram,rowX,Fin.sum_univ_three]
  ring

lemma gram_yy (N i j k : ℕ) : gram (rowY N i j k) (rowY N i j k) =
    gram (rowX N j i k) (rowX N j i k) := by
  simp [gram,rowY,rowX,Fin.sum_univ_three]

lemma gram_xy (N i j k : ℕ) : gram (rowX N i j k) (rowY N i j k) =
    -(centered N j * conj (centered N i) * filterAt N k) := by
  rw [← avg_sq]
  simp [gram,rowX,rowY,Fin.sum_univ_three,centered]
  ring

#print axioms rowX_null
#print axioms rowY_null
#print axioms gram_gradient
#print axioms gram_xx
#print axioms gram_yy
#print axioms gram_xy

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
