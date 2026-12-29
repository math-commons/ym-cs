import BellUniform
/-!
# Gaussian approximation and zero-free disks at the fluctuation scale
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def gaussian (s : ℝ) (z : ℂ) := Complex.exp (quadratic s z)

lemma gaussian_entire (s : ℝ) : Differentiable ℂ (gaussian s) := by
  unfold gaussian quadratic
  fun_prop

lemma recover (N : Shape) (k : ℤ) (β h : ℝ) (z : ℂ) :
    tr N k β h z - gaussian (speed N k β h) z =
      error N k β h z * gaussian (speed N k β h) z := by
  rw [error,gaussian,sub_mul,mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,
    mul_one,one_mul]

lemma zero_test (v : Control N k β h 1) (a : ‖z-β‖ ≤ t*h)
    (u : ∀ w, ‖w‖ ≤ t → ‖error N k β h w‖ < 1) : complexZ N z k ≠ 0 := by
  rcases v.step.eq_or_lt with p|p
  · rw [← p,mul_zero] at a
    have a := sub_eq_zero.mp (norm_eq_zero.mp (a.antisymm (norm_nonneg _)))
    rw [a,real_axis,(strict_trace N v.base.le k).1]
    exact Complex.ofReal_ne_zero.mpr (strict_trace N v.base.le k).2.ne'
  intro e
  have m := u (((β:ℂ)-z) / h) (by
    rw [norm_div,norm_sub_rev,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p]
    exact a)
  rw [error,rewrite_tr _ _ v.base,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),
    Halving.centered,sub_sub_cancel,e,zero_div,zero_mul,zero_mul,zero_sub,norm_neg,norm_one] at m
  exact lt_irrefl _ m

variable (w₁ : Window lmt W k b g) (q : Family lmt W b L)
include w₁ q

theorem Window.zeros (t : ℝ) :
    ∀ᶠ i in lmt, ∀ s : ℂ, ‖s-b i‖ ≤ t * g i → complexZ (W i) s k ≠ 0 := by
  filter_upwards [w₁.control q,w₁.relative q t one_pos] with i v u s a
  exact zero_test v a u

theorem Window.approx (t : ℝ) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t →
      ‖tr (W i) k (b i) (g i) z - gaussian (speed (W i) k (b i) (g i)) z‖ < δ := by
  filter_upwards [w₁.control q,w₁.relative q t (div_pos e (exp_pos (2048*t^2)))] with i v u z a
  have f := u z a
  rw [lt_div_iff₀ (exp_pos _)] at f
  rw [recover,norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans
    (exp_le_exp.mpr (quad_norm v a))) (norm_nonneg _)) f

#print axioms gaussian_entire
#print axioms recover
#print axioms zero_test
#print axioms Window.zeros
#print axioms Window.approx
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
