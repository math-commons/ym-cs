import ParityBlochReality
import ParityBlochProbe
/-!
# Fourier coefficients of the two actual link probes

The real part in the whitened profile has no effect on these rows.
The zero stiffness mode uses the same total division as the Maxwell
law and makes zero contribution.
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
open YMCS.Curvature.Block.Clover

lemma polarization (v : Rows) (n : ℕ) (i : Axis) (x : Point L) (k : Grid L) :
    (∑ a : Axis, modeRay v L n (k.1,k.2.1,k.2.2,a) *
      conj (mono L (k.1,k.2.1,k.2.2,a) x i)) = charOf k (-x) * probe v n i k := by
  have m (a : Axis) : mono L (k.1,k.2.1,k.2.2,a) x i =
      if i = a then charOf k x * (1 / (scale L k.1 k.2.1 k.2.2:ℂ)) else 0 := by
    change charOf k x * Fourier.polar L k.1 k.2.1 k.2.2 a i = _
    rw [Fourier.polar,mul_ite,mul_zero]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [m,if_pos rfl,map_mul,Cells.inv_char,map_div₀,map_one,Complex.conj_ofReal]
    simp only [modeRay,ray,probe,filterRow,stiffness]
    rw [← scale_sq]
    ring
  intro a _ h
  rw [m,if_neg (Ne.symm h),map_zero,mul_zero]

theorem probe_field {v : Rows} (h : realRow v) (n : ℕ) (i : Axis) :
    component (profile L v n) i = synthesize (probe v n i) := by
  funext x
  have a : ∑ r : Mode L, modeRay v L n r * conj (mono L r x i) =
      synthesize (probe v n i) x := by
    rw [synthesize]
    simp only [← polarization,Fintype.sum_prod_type]
  rw [component,profile,a,real_probe h]

theorem outgoing (p k : Grid L) (n : ℕ) (i : Axis) :
    coeff p (moveBy p k) (component (profile L rowX n) i) = probe rowX n i k := by
  rw [probe_field real_X,select]

theorem returning (p k : Grid L) (j : Axis) :
    coeff (moveBy p k) p (component (profile L rowY 0) j) = conj (probe rowY 0 j k) := by
  rw [probe_field real_Y,select_return,probe_opposite real_Y]

#print axioms probe_field
#print axioms outgoing
#print axioms returning
end YMCS.Curvature.Block.Wilson.Bloch
end
