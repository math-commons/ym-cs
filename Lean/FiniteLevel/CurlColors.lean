import CurlFactor
/-!
# The color trace in the Gaussian comparison with both sites on an axis
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev Color := Fin 3

def mixed (x y : Color → E) (z : E) : ℝ := ∑ c, bil (x c) (y c) z

variable {X Y U V : Color → E}

structure Blocks (X Y U V : Color → E) (a : ℝ) : Prop where
  transverse : ∀ c d, Ortho (X c) (Y c) (U d) (V d)
  xx : ∀ c d, ⟪X c,U d⟫ = if c = d then a else 0
  yy : ∀ c d, ⟪Y c,V d⟫ = if c = d then a else 0

variable {a : ℝ}

lemma Blocks.mean (h : Blocks X Y U V a) : ∫ z, mixed X Y z ∂stdGaussian E = 0 := by
  unfold mixed bil
  rw [integral_finsetSum _ (fun c _ => gaussian_integrable (X c) (Y c))]
  exact sum_eq_zero fun c _ => (gaussian_inner (X c) (Y c)).trans (h.transverse c c).first

lemma Blocks.int (h : Blocks X Y U V a) :
    Integrable (fun z => mixed X Y z * mixed U V z) (stdGaussian E) := by
  simp only [mixed,sum_mul]
  simp only [mul_sum]
  change Integrable (fun z => ∑ c, ∑ d, quad (X c) (Y c) (U d) (V d) z) (stdGaussian E)
  exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
    (h.transverse c d).integrable

theorem Blocks.value (h : Blocks X Y U V a) :
    ∫ z, mixed X Y z * mixed U V z ∂stdGaussian E = 3*a^2 := by
  simp only [mixed,sum_mul]
  simp only [mul_sum]
  change ∫ z, ∑ c, ∑ d, quad (X c) (Y c) (U d) (V d) z ∂stdGaussian E = _
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun d _ =>
    (h.transverse c d).integrable)]
  have f (c : Color) : ∫ z, ∑ d, quad (X c) (Y c) (U d) (V d) z ∂stdGaussian E = a^2 := by
    rw [integral_finsetSum _ (fun d _ => (h.transverse c d).integrable)]
    rw [sum_congr rfl (fun d _ => (h.transverse c d).factor)]
    simp [h.xx,h.yy,ite_mul,mul_ite,pow_two]
  rw [sum_congr rfl (fun c _ => f c)]
  simp [Color]

#print axioms Blocks.mean
#print axioms Blocks.int
#print axioms Blocks.value

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
