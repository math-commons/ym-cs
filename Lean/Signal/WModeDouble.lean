import WModeHalf
/-! Exact finite reduction of the difference of two translated real probes. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {G : Type} [AddCommGroup G] [Fintype G] {r : G}

lemma reindex (e : r+r = 0) (p H : G → ℝ) :
    (∑ x, (p x-p (x+r))*H x) = ∑ x, p x*(H x-H (x+r)) := by
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ ?_
  intro x
  change _ = p (x+r)*H (x+r+r)
  rw [add_assoc,e,add_zero]

lemma double (e : r+r = 0) (p K : G → ℝ) :
    avg2 (fun x => p x-p (x+r)) (fun x y => K (x-y)) =
      2*avg2 p (fun x y => K (x-y)-K (x-y+r)) := by
  have z : -r=r := neg_eq_of_add_eq_zero_right e
  unfold avg2
  simp only [mul_assoc,← mul_sum]
  rw [reindex e,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [reindex e,reindex e,← sum_sub_distrib,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [show x-(y+r) = x-y+r by rw [sub_add_eq_sub_sub,sub_eq_add_neg _ r,z],
    show x+r-y=x-y+r by abel,add_sub_add_right_eq_sub]
  ring

lemma avg2_scale {X : Type} [Fintype X] (p : X → ℝ) (K : X → X → ℝ)
    {m : ℝ} (e : 0 < m) :
    avg2 p K = m^2 * avg2 (fun x => p x / m) K := by
  simp only [avg2,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by field_simp

lemma as_sum (p : EvenBox N) (f : Bump) (β : ℝ) (k a : ℕ) (t : ℤ) :
    jump N β k a t (localTest f) = avg2 (signed f N)
      (fun x y => (diff N β k a t ((N 2).val/2) (x-y)).re) := by
  rw [jump,diff_contrast]
  simp only [against,stencil,true_weights f p,Complex.conj_ofReal,Complex.re_sum,
    ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,avg2]

def benefit (N : Shape) (β : ℝ) (k a : ℕ) (t : ℤ) (x y : Plane.Base N) :=
  (diff N β k a t ((N 2).val/2) (x-y)).re - (diff N β k a t ((N 2).val/2) (x-y+halfSite N)).re

theorem as_mean (p : EvenBox N) (f : Bump) (h : 0 < f.total N) (β : ℝ) (k a : ℕ) (t : ℤ) :
    jump N β k a t (localTest f) = 2 * (f.total N ^ 2 * avg2 (Time.Separation.weight f N) (benefit N β k a t)) := by
  rw [as_sum p]
  exact (double (doubled p) (f.price N) (fun v => (diff N β k a t ((N 2).val/2) v).re)).trans
    (congrArg (2 * ·) (avg2_scale _ _ h))

#print axioms as_mean

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
