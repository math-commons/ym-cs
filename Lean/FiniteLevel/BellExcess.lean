import BellChoice
/-!
# Real increments at moving arguments and the measured variance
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

lemma error_real (N : Shape) (k : ℤ) (p : 0 < β) (u : 0 ≤ β-x*h) :
    error N k β h (x:ℂ) =
      ↑(exp (excess N k β (β-x*h) - speed N k β h * x^2/2) - 1) := by
  rw [error,real_tr N k p u,quadratic,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_exp,Complex.ofReal_exp,Complex.ofReal_sub,sub_eq_add_neg (↑(excess N k β (β-x*h)):ℂ),
    Complex.exp_add]
  push_cast
  rfl

theorem Window.real_curve (u : Window lmt W k b g) (q : Family lmt W b L)
    {r : I → ℝ} (f : Tendsto r lmt (𝓝 s)) :
    Tendsto (fun i => excess (W i) k (b i) (b i-r i*g i) -
      speed (W i) k (b i) (g i) * (r i)^2/2) lmt (𝓝 0) := by
  have j := f.mul u.scale
  rw [mul_zero] at j
  have y := f.abs.eventually (gt_mem_nhds (lt_add_one |s|))
  have t : Tendsto (fun i => exp (excess (W i) k (b i) (b i-r i*g i) -
      speed (W i) k (b i) (g i) * (r i)^2/2)) lmt (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [q.good,j.eventually (gt_mem_nhds one_pos),y,
      u.relative q (|s|+1) e] with i v z a m
    have b' := v.2.pos
    have d : 0 ≤ b i-r i*g i := by
      rw [← mul_div_assoc,div_lt_iff₀ b'] at z
      linarith only [z]
    have l := m (r i) (by rw [Complex.norm_real,Real.norm_eq_abs];exact a.le)
    rw [error_real _ _ b' d,Complex.norm_real,Real.norm_eq_abs] at l
    rwa [Real.dist_eq]
  have z := t.log one_ne_zero
  simpa only [Real.log_exp,Real.log_one] using z

theorem Window.real_chord (u : Window lmt W k b g) (q : Family lmt W b L)
    {r : I → ℝ} (f : Tendsto r lmt (𝓝 s)) :
    Tendsto (fun i => chord (W i) k (b i) (r i*g i) -
      speed (W i) k (b i) (g i) * (r i)^2) lmt (𝓝 0) := by
  have z := (u.real_curve q f.neg).add (u.real_curve q f)
  rw [zero_add] at z
  refine z.congr fun i => ?_
  rw [neg_mul,sub_neg_eq_add,neg_sq,chord_eq]
  ring

#print axioms error_real
#print axioms Window.real_curve
#print axioms Window.real_chord
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
