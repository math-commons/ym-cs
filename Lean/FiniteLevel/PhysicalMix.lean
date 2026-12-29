import PhysicalBalance
/-!
# Complex convergence on common volume scales and a normalized coefficient identity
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

theorem Family.vanish (q : Family lmt W b L) (w : Family lmt U b H)
    (p : Prices 1 D) (k : ℤ) :
    Micro.Vanishing lmt (fun i => contrastAt (W i) (U i) k (b i))
      (fun i => diskSize (W i) (U i) (b i) (Mirror.fee k D)) := by
  constructor
  · filter_upwards [q.prepaid,w.prepaid] with i a v
    exact control a v p k
  intro t a _ ε e
  obtain ⟨P,h,_⟩ := Descent.common_profile k one_pos
  let c := Mirror.fee k D
  have r := q.shift U c t
  have g := (r.balance_limit (w.shift_right W c t) h).sub (q.balance_limit w h)
  rw [sub_self] at g
  filter_upwards [q.good,r.good,Metric.tendsto_nhds.mp g _ e] with i u v f
  refine ⟨↑(-t),?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos a]
  rw [real_shift _ _ _ u.2.pos v.2.pos,Complex.norm_real,Real.norm_eq_abs]
  rw [Real.dist_eq,sub_zero] at f
  exact f

lemma analytic {f : ℂ → ℂ} {R : ℝ} (h : Micro.Disk f R) (d : ℕ) : ContDiffAt ℂ d f 0 := by
  have y : DifferentiableOn ℂ f (Metric.closedBall 0 R) := by
    intro z t
    rw [Metric.mem_closedBall,dist_zero_right] at t
    exact (h.smooth z t).differentiableWithinAt
  exact (y.analyticAt (Metric.closedBall_mem_nhds _ h.pos)).contDiffAt

theorem index_eq (u : ready N β) (v : ready M β) (p : Prices 1 D) (k : ℤ) (d : ℕ) :
    Micro.coef (contrastAt N M k β) (diskSize N M β (Mirror.fee k D)) d =
      (fraction M N:ℂ) * (fraction N M:ℂ)^d * indexAt N k β (Mirror.fee k D) d -
        (fraction N M:ℂ) * (fraction M N:ℂ)^d * indexAt M k β (Mirror.fee k D) d := by
  have a := analytic (regular u p k) d
  have b := analytic (regular v p k) d
  unfold Micro.coef contrastAt indexAt
  rw [iteratedDeriv_fun_sub (contDiffAt_const.mul a) (contDiffAt_const.mul b),
    iteratedDeriv_const_mul _ a,iteratedDeriv_const_mul _ b]
  rw [mul_sub,sub_div]
  congr 1
  · rw [diskSize,Complex.ofReal_mul,mul_pow]
    unfold Micro.coef
    ring
  rw [symmetric,diskSize,Complex.ofReal_mul,mul_pow]
  unfold Micro.coef
  ring

#print axioms Family.vanish
#print axioms analytic
#print axioms index_eq

end Physical

end YMCS.Marked.FiniteLevel.Flow
