import FacetCore
import SourcePartition
/-!
# Entire partition function bounded on each vertical line by the real-coupling trace
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

open Mirror.Perturb
variable {β : ℝ} {k : ℤ}

def waves (f : Place N → Field N → ℝ)
    (a : ∀ e, Continuous (f e)) (b : ∀ e U V, agree e U V → f e U = f e V)
    (t : ℝ) : Tests N where
  fn e U := Complex.exp (↑(t * f e U) * Complex.I)
  cont e := by have := a e; fun_prop
  bound _ _ := (Complex.norm_exp_ofReal_mul_I _).le
  depends e U V h := by rw [b e U V h]

theorem wave (d : EvenBox N) (β : ℝ) (k : ℤ)
    (f : Place N → Field N → ℝ)
    (a : ∀ e, Continuous (f e)) (b : ∀ e U V, agree e U V → f e U = f e V)
    (t : ℝ) :
    ‖expectation β k (fun U => Complex.exp (↑(t * ∑ e, f e U) * Complex.I))‖ ≤ 1 := by
  have h := (waves f a b t).normalized d β k
  unfold Tests.full at h
  simpa only [waves,mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum] using h

theorem partition (d : EvenBox N) (k : ℤ) (s : ℂ) :
    ‖complexZ N s k‖ ≤ ‖Z N s.re k‖ := by
  let A := waves (mark (N:=N) true) (mark_cont true) (fun _ _ _ h => agree_mark h) (-s.im)
  refine le_trans (le_of_eq ?_) (A.contraction d s.re k)
  unfold complexZ
  refine congrArg Norm.norm (integral_congr_ae (ae_of_all _ fun U => ?_))
  have m : A.full U = Complex.exp (↑(-s.im * energy U) * Complex.I) := by
    rw [← sum_mark]
    simp only [A,Tests.full,waves,mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  dsimp only
  rw [m,density,Torus.gauge,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_neg,mul_right_comm,← Complex.exp_add]
  congr 2
  conv_lhs => rw [← s.re_add_im]
  ring

#print axioms wave
#print axioms partition
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
