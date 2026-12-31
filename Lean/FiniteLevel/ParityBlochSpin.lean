import ParityBlochHop
/-!
# The spin factor at each end of an oriented link

The free symbol uses momentum q. A link between p and r uses the
derivative of the symbol at their midpoint and the oriented half-link
phase. This identity retains the two spin projectors.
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

def minus (i : Axis) (s t : Spin) := (1 - gamma i) s t / 2
def plus (i : Axis) (s t : Spin) := (1 + gamma i) s t / 2
def middle (p r : Triple) : Triple := fun i => (p i + r i) / 2
def offset (p r : Triple) (i : Axis) := cis ((r i - p i) / 2)

lemma cis_angle (a : ℝ) : cis a = (Real.cos a:ℂ) + Real.sin a * Complex.I := by
  rw [cis,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

lemma axis_free (a : ℝ) (i : Axis) (s t : Spin) :
    -(minus i s t * cis a + plus i s t * cis (-a)) =
      -(Real.cos a:ℂ) * (1:Spinor) s t + Complex.I * Real.sin a * gamma i s t := by
  rw [minus,plus,Matrix.add_apply,Matrix.sub_apply,cis_angle,cis_angle,Real.cos_neg,
    Real.sin_neg,Complex.ofReal_neg]
  ring

theorem free_spin (p : Triple) (s t : Spin) :
    2 * (1:Spinor) s t - ∑ i, (minus i s t * cis (p i) + plus i s t * cis (-p i)) =
      YMCS.Terminal.Band.symbol p s t := by
  rw [sub_eq_add_neg,← sum_neg_distrib]
  simp only [axis_free,YMCS.Terminal.Band.symbol,gamma_rep,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,sine,sum_add_distrib,even,Complex.ofReal_sub,
    Complex.ofReal_ofNat,Fin.sum_univ_three]
  ring

lemma axis_vertex (p : Triple) (i : Axis) (s t : Spin) :
    -(minus i s t * cis (p i) * Complex.I +
      plus i s t * cis (-p i) * (-Complex.I)) =
        YMCS.Terminal.Band.vertex p i s t := by
  rw [YMCS.Terminal.Band.link,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,minus,plus,Matrix.add_apply,Matrix.sub_apply,cis_angle,
    cis_angle,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  linear_combination -((1:Spinor) s t * (Real.sin (p i):ℂ)) * Complex.I_sq

theorem link_spin (p r : Triple) (i : Axis) (s t : Spin) :
    -(minus i s t * cis (r i) * Complex.I +
      plus i s t * cis (-p i) * (-Complex.I)) =
      offset p r i * YMCS.Terminal.Band.vertex (middle p r) i s t := by
  have h : cis (r i) = offset p r i * cis (middle p r i) := by
    rw [offset,← cis_add]
    unfold middle
    congr 1
    ring
  have k : cis (-p i) = offset p r i * cis (-middle p r i) := by
    rw [offset,← cis_add]
    unfold middle
    congr 1
    ring
  rw [← axis_vertex,h,k]
  ring

#print axioms free_spin
#print axioms link_spin
end YMCS.Curvature.Block.Wilson.Bloch
end
