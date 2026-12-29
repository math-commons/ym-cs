import BellTransform
/-!
# An analytic logarithm on a fixed fraction of the chord radius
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

structure Control (N : Shape) (k : ℤ) (β h R : ℝ) : Prop where
  even : EvenBox N
  base : 0 < β
  step : 0 ≤ h
  radius : 0 < R
  fits : 0 ≤ β-R*h
  small : chord N k β (R*h) ≤ 1/2

lemma transform_le (u : EvenBox N) (k : ℤ) (p : 0 < β) (a : 0 ≤ h)
    (b : 0 ≤ β-R*h) (j : ‖z‖ ≤ R) :
    ‖tr N k β h z‖ ≤ exp (chord N k β (R*h)) := by
  have m := (Complex.abs_re_le_norm z).trans j
  have x : |z.re*h| ≤ R*h := by rw [abs_mul,abs_of_nonneg a]; exact mul_le_mul_of_nonneg_right m a
  have v : 0 ≤ β-z.re*h := by linarith [(le_abs_self _).trans x]
  refine (vertical u k p h z).trans ?_
  rw [real_tr N k p v,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  exact excess_upper u k b (mul_nonneg ((norm_nonneg _).trans j) a) x

lemma Control.disk (q : Control N k β h R) : Micro.Disk (tr N k β h) R := by
  refine ⟨q.radius,fun _ _ => entire _ _ _ _ _,fun z j => ?_⟩
  refine (transform_le q.even k q.base q.step q.fits j).trans ((exp_le_exp.mpr q.small).trans ?_)
  have r : exp (1/2) * exp (1/2) < 4 := by rw [← exp_add]; norm_num; linarith [exp_one_lt_d9]
  nlinarith

lemma Control.close (q : Control N k β h R) (j : ‖z‖ ≤ R/32) : ‖tr N k β h z-1‖ ≤ 1/8 := by
  have p := q.radius
  have a : ‖z/(R:ℂ)‖ ≤ 1/32 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p]
    linarith
  have b := q.disk.tail a (by norm_num) 1
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')] at b
  simp only [sum_range_one,Micro.coef,iteratedDeriv_zero,pow_zero,Nat.factorial_zero,
    Nat.cast_one,mul_one,div_one,at_zero N k q.base h] at b
  exact b.trans (by norm_num)

lemma Control.logs (q : Control N k β h R) (j : ‖z‖ ≤ R/32) :
    ‖logTr N k β h z‖ ≤ 1/2 := by
  have y := Complex.norm_log_one_add_half_le_self ((q.close j).trans (by norm_num))
  rw [add_sub_cancel] at y
  unfold logTr
  linarith only [y,q.close j]

lemma Control.log_disk (q : Control N k β h R) : Micro.Disk (logTr N k β h) (R/32) := by
  refine ⟨div_pos q.radius (by norm_num),?_,fun _ j => (q.logs j).trans (by norm_num)⟩
  intro z j
  have a := (Complex.abs_re_le_norm _).trans (q.close j)
  rw [Complex.sub_re,Complex.one_re] at a
  have e : 0 < (tr N k β h z).re := by linarith [(abs_le.mp a).1]
  exact (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl e))).comp z
    (entire _ _ _ _ z)

#print axioms transform_le
#print axioms Control.disk
#print axioms Control.close
#print axioms Control.logs
#print axioms Control.log_disk
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
