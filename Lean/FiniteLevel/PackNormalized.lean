import PackSigned
/-!
# Normalized signed inequality with exact cancellation of the bulk factors
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}


def scaleTable (m : ℝ) (V : S → S → ℂ) : S → S → ℂ := fun i j => (m:ℂ) * V i j

lemma diag_scale (m : ℝ) (V : S → S → ℂ) :
    totalDiag (scaleTable m V) = m * totalDiag V := by
  simp only [totalDiag,scaleTable,Complex.re_ofReal_mul,Finset.mul_sum]

lemma cost_scale (m n : ℝ) (V W : S → S → ℂ) :
    crossCost (scaleTable m V) (scaleTable n W) = (m*n) * crossCost V W := by
  simp only [crossCost,scaleTable,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show (m:ℂ) * V j i * ((n:ℂ) * W i j) = ((↑(m*n)):ℂ) * (V j i * W i j) by
    push_cast; ring,Complex.re_ofReal_mul]

lemma cancel (V W : S → S → ℂ) (C P Q : ℝ) (q : 0 < Q)
    (h : totalDiag (scaleTable Q W)^2 ≤ C *
      crossCost (scaleTable P V) (scaleTable Q W)) :
    totalDiag W^2 ≤ C*P/Q * crossCost V W := by
  rw [diag_scale,cost_scale] at h
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos q)).mp
  calc
    _ = (Q * totalDiag W)^2 := by ring
    _ ≤ C * (P * Q * crossCost V W) := h
    _ = _ := by field_simp

def corr (β : ℝ) (l a b r : ℕ) (f : S → Port a b r → ℂ) (i j : S) :=
  readings a b r (density β l) f i j / (mass β l a b r r:ℂ)

omit [Fintype S] in
lemma rescale (p : 0 ≤ β) (l a b r : ℕ) (f : S → Port a b r → ℂ) :
    scaleTable (mass β l a b r r) (corr β l a b r f) =
      readings a b r (density β l) f := by
  funext i j
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (mass_pos p l a b r).ne')

def ratio (β : ℝ) (l a b r s t v : ℕ) :=
  mass β l a b t t * mass β l a b s s * mass β l a b r r / mass β l a b v v

theorem normalized (p : 0 ≤ β) (l a b : ℕ)
    (e : u = s+1+r) (d : v = u+1+t)
    (f : S → Port a b r → ℂ) (c : ∀ i, Continuous (f i)) :
    let V := corr β l a b r f
    let W := corr β l a b v (place e d f)
    totalDiag W ^ 2 ≤ ratio β l a b r s t v * crossCost V W := by
  intro V W
  apply cancel V W _ _ _ (mass_pos p l a b v)
  unfold V W
  rw [rescale p,rescale p]
  exact signed p l a b e d f c

#print axioms diag_scale
#print axioms cost_scale
#print axioms cancel
#print axioms rescale
#print axioms normalized
end YMCS.Marked.FiniteLevel.Packing
