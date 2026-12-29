import SUExponential

open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum.Colour
open Prediction
noncomputable section

abbrev Triple := EuclideanSpace ℝ Axis
def lie (x : Triple) := algebra x

lemma skew (x : Triple) : (lie x)ᴴ = -lie x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lie,algebra,conjTranspose_apply] <;> ring

lemma faithful : Function.Injective lie := by
  intro x y h
  ext i
  apply Complex.ofReal_injective
  exact (color_algebra _ _).symm.trans ((congrArg (fun m => color m i) h).trans (color_algebra _ _))

def unpack (m : Block) : Triple := WithLp.toLp 2 (fun i => (color m i).re)

lemma recovered {m : Block} (t : m.trace = 0) (s : mᴴ = -m) : lie (unpack m) = m := by
  have a := congrArg (fun A : Block => A 0 0) s
  have b := congrArg (fun A : Block => A 1 0) s
  simp only [conjTranspose_apply,Complex.star_def,Matrix.neg_apply] at a b
  have hr : (m 0 0).re = 0 := by
    have z := congrArg Complex.re a
    simp only [Complex.neg_re,Complex.conj_re] at z
    linarith
  have e : m 1 0 = -conj (m 0 1) := by rw [b,neg_neg]
  have f : m 1 1 = -(m 0 0) := eq_neg_of_add_eq_zero_right (by rwa [trace_fin_two] at t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [lie,algebra,unpack,color,e,f,hr,
      show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

def turn (g : SU) (x : Triple) := unpack (g.val * lie x * (g⁻¹).val)

theorem represent (g : SU) (x : Triple) :
    lie (turn g x) = g.val * lie x * (g⁻¹).val := by
  refine recovered ((conjugated_trace g _).trans (trace_algebra x)) ?_
  have a (h : SU) : h.valᴴ = (h⁻¹).val := rfl
  rw [conjTranspose_mul,conjTranspose_mul,a,a,inv_inv,skew,neg_mul,mul_neg,
    mul_assoc]

lemma measure (x : Triple) : (lie x).det = (‖x‖^2 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs,lie,algebra,det_fin_two]
  simp
  ring_nf
  simp [Complex.I_sq]
  ring

end
end YMCS.Torus.Vacuum.Colour
