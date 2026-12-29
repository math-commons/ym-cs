import CutEstimate

/-!
# A scalar graph certificate suffices for every complex matrix entry
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace


open Matrix
variable {ι κ I : Type} [Fintype ι] [Fintype κ] [Fintype I]
    {p : ι → ℝ} {w : κ → ℝ} {s t : κ → ι} {P : FieldM ι I} {γ v : ℝ}

def ScalarTest (p : ι → ℝ) (w : κ → ℝ) (s t : κ → ι) (γ : ℝ) :=
  ∀ u : ι → ℝ, γ * (∑ x, p x * (u x - ∑ y, p y * u y)^2) ≤
    ∑ e, w e * (u (s e) - u (t e))^2

def squares (p : ι → ℝ) (P : FieldM ι I) :=
  ∑ i, ∑ j, ∑ x, p x * ((P x i j).re^2 + (P x i j).im^2)

lemma by_entry (p : ι → ℝ) (a : ∀ x, (P x).IsHermitian) :
    ∑ x, p x * (P x * P x).trace.re = squares p P := by
  simp only [squares,fun x => tr_square (a x),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma matrix_graph (b : ScalarTest p w s t γ) (a : ∀ x, (P x).IsHermitian) :
    γ * fluct p P ≤ ∑ e, w e *
      ((P (s e) - P (t e)) * (P (s e) - P (t e))).trace.re := by
  have j : ∀ x, (centered p P x).IsHermitian :=
    fun x => (a x).sub (avg_hermitian p a)
  have k : ∀ e, (P (s e) - P (t e)).IsHermitian := fun e => (a _).sub (a _)
  change γ * (∑ x, p x * (centered p P x * centered p P x).trace.re) ≤ _
  rw [by_entry p j,by_entry w k]
  simp only [squares,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
  have u := b (fun x => (P x i l).re)
  have y := b (fun x => (P x i l).im)
  simpa only [centered,Matrix.sub_apply,avg_eval,Complex.sub_re,Complex.sub_im,
    Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    mul_add,mul_sum,sum_add_distrib] using add_le_add u y

theorem graph_estimate (h : Law p) (b : ScalarTest p w s t γ)
    (a : ∀ x, (P x).IsHermitian) (j : 0 < γ)
    (q : ∑ e, w e * ((P (s e) - P (t e)) * (P (s e) - P (t e))).trace.re ≤ γ * v) :
    Estimate p P v := by
  have k := le_of_mul_le_mul_left ((matrix_graph b a).trans q) j
  rw [matrix_variance h] at k
  exact .direct (by linarith only [k])

#print axioms by_entry
#print axioms matrix_graph
#print axioms graph_estimate

end YMCS.Five.Exterior.Slab.Integrated
