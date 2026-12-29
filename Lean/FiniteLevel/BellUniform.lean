import BellRatio
/-!
# The centered transform divided by its matching Gaussian tends to one on compact sets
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

variable (w₁ : Window lmt W k b g) (q : Family lmt W b L)
include w₁ q

theorem Window.error_near (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖smallError (W i) k (b i) (g i) z‖ < δ := by
  filter_upwards [w₁.control q,w₁.local_log q (lt_min one_pos (half_pos e))] with i v y z j
  rw [error_exp v j]
  have a := lt_min_iff.mp (y z j)
  exact (Complex.norm_exp_sub_one_le a.1.le).trans_lt (by linarith only [a.2])

theorem Window.error_far (a : 1 ≤ R) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ R → ‖smallError (W i) k (b i) (g i) z‖ < δ := by
  refine Micro.expand (fun i => error_entire (W i) k (b i) (g i)) (fun _ v => w₁.error_near q v) a
    (C:=exp ((2*R)^2/4) * exp (2048*(2*R)^2) + 1) ?_ e
  have y := zero_lt_one.trans_le a
  filter_upwards [w₁.control q,(shifted q w₁.scale (2*R)).good,
    w₁.cost (2*R) (by positivity)] with i v d m z j
  refine error_bound v ?_ d.2.pos.le m
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/32)]
  linarith [norm_nonneg z]

theorem Window.relative (t : ℝ) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t → ‖error (W i) k (b i) (g i) z‖ < δ := by
  filter_upwards [w₁.error_far q (le_max_left 1 (32*t)) e] with i v z j
  have h : ‖(32:ℂ)*z‖ ≤ max 1 (32*t) := by
    rw [norm_mul,Complex.norm_ofNat]
    exact le_max_of_le_right (by linarith)
  have m := v _ h
  rw [smallError,← mul_assoc,show (↑((1:ℝ)/32):ℂ) * 32 = 1 by norm_num,one_mul] at m
  exact m

#print axioms Window.error_near
#print axioms Window.error_far
#print axioms Window.relative
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
