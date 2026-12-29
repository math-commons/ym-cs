import CutLengthBound
/-!
# Normalized complex log coefficients for a box of either length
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
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

open Micro

def widthAt (N : Shape) (β c : ℝ) := β / (96 * exp c * BulkFree.volume N)

lemma width_pos (N : Shape) (q : 0 < β) (c : ℝ) : 0 < widthAt N β c := by
  have t : 0 < BulkFree.volume N := by unfold BulkFree.volume; exact_mod_cast Fintype.card_pos
  unfold widthAt
  positivity

lemma regular (u : ready N β) (p : Prices 1 D) (k : ℤ) :
    Disk (Micro.jump N k β) (widthAt N β (Mirror.fee k D)) := by
  have w := Mirror.fund p k u.2.2
  rw [widthAt,← price_id]
  refine ⟨radius_pos (by linarith [u.2.1]) _ _,fun _ => free_at u.1 u.2.1 p w,fun _ e => ?_⟩
  exact (free_bound u.1 u.2.1 p w e).trans (by norm_num)

def indexAt (N : Shape) (k : ℤ) (β c : ℝ) (d : ℕ) :=
  Micro.coef (Micro.jump N k β) (widthAt N β c) d

lemma Disk_sub {f g : ℂ → ℂ} {R : ℝ} (a : Disk f (2*R)) (b : Disk g R)
    (d : ℕ) :
    Micro.coef (fun z => 2*f z - g z) R d = 2 / (2:ℂ)^d * Micro.coef f (2*R) d - Micro.coef g R d := by
  have smooth (f : ℂ → ℂ) (r : ℝ) (h : Disk f r) : ContDiffAt ℂ d f 0 := by
    have y : DifferentiableOn ℂ f (Metric.closedBall 0 r) := by
      intro z t
      rw [Metric.mem_closedBall,dist_zero_right] at t
      exact (h.smooth z t).differentiableWithinAt
    exact (y.analyticAt (Metric.closedBall_mem_nhds _ h.pos)).contDiffAt
  have t := smooth f _ a
  have v := smooth g _ b
  rw [Micro.coef,Micro.coef,Micro.coef,iteratedDeriv_fun_sub (contDiffAt_const.mul t) v,
    iteratedDeriv_const_mul 2 t,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_pow]
  have e : (2:ℂ)^d ≠ 0 := by positivity
  field_simp

lemma twice (β c : ℝ) (n m j : ℕ) :
    widthAt (unitBox n m j 1) β c = 2 * widthAt (unitBox n m j 2) β c := by
  rw [widthAt,widthAt,show BulkFree.volume (unitBox n m j 2) = 2 * size n m j from
    copies (regularGrid m) n (j+1)]
  change β / (96 * exp c * size n m j) = _
  ring

#print axioms width_pos
#print axioms regular
#print axioms Disk_sub
#print axioms twice

end Halving

end YMCS.Marked.FiniteLevel.Flow
