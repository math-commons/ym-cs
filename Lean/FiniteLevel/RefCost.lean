import RefCurrent
/-!
# The linear strip discrepancy stays macroscopic in the Gaussian comparison law
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
open FiveBox Torus
variable {L : ℕ+} {m p q : ℕ}


open ProbabilityTheory
open scoped RealInnerProductSpace

def line (c : Color) (m : ℕ) (A : Config L) :=
  (∑ p ∈ range m, (A c (alongZ L p) 2 - A c (alongZ L p + stepVec L 0) 2)) +
    (A c (alongZ L m) 0 - A c 0 0)

lemma realization (c : Color) (m : ℕ) (z : Noise L) :
    line c m (link L z) = ⟪current L c m,z⟫ := by
  rw [real_inner_comm]
  simp only [current,inner_add_right,inner_sum,long,cap,inner_sub_right,line,link]

theorem moment (c : Color) (h : m ≤ L.val) :
    (∫ A, line c m A ^ 2 ∂law L) =
    ((m:ℝ)-(m:ℝ)^2/(L:ℝ)^3 + ‖cap L c m‖^2)/2 := by
  rw [integrate (f:=fun A : Config L => line c m A ^ 2) (by unfold line; fun_prop)]
  simp only [realization,pow_two (⟪current L c m,_⟫),gaussian_inner]
  have t := (realized L c m).trans (exact_energy h)
  rw [← real_inner_self_eq_norm_sq]
  apply Complex.ofReal_injective
  push_cast
  rw [t,closing]
  ring

theorem cost (c : Color) (h : m ≤ L.val) (b : 2 ≤ L.val) :
    (m:ℝ)/4 ≤ ∫ A, line c m A ^ 2 ∂law L := by
  rw [moment c h]
  have a : 2 ≤ (L:ℝ) := by exact_mod_cast b
  have d : (m:ℝ) ≤ (L:ℝ) := by exact_mod_cast h
  have e : 2*(m:ℝ) ≤ (L:ℝ)^3 := by
    nlinarith [mul_nonneg (show 0 ≤ (L:ℝ) by linarith)
      (show 0 ≤ (L:ℝ)^2-2 by nlinarith)]
  have f : (m:ℝ)^2/(L:ℝ)^3 ≤ (m:ℝ)/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ m by positivity)]
  linarith [sq_nonneg ‖cap L c m‖]

#print axioms realization
#print axioms moment
#print axioms cost

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
