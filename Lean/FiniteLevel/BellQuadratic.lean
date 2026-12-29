import BellJet
import BellCubic
/-!
# Uniform convergence of the local logarithm to its moving second term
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

def quadratic (s : ℝ) (z : ℂ) := (s:ℂ) * z^2 / 2

lemma nonneg (v : Control N k β h R) : 0 ≤ speed N k β h :=
  mul_nonneg (sq_nonneg h) (Facet.variance_nn v.even _ v.base.le)

lemma evaluate (v : Control N k β h R) (a : ℝ) (z : ℂ) :
    jet (logTr N k β h) a z = quadratic (speed N k β h) ((a:ℂ)*z) := by
  have e : logTr N k β h 0 = 0 := by
    rw [logTr,at_zero _ _ v.base,Complex.log_one]
  simp only [jet,Micro.coef,iteratedDeriv_zero,e,iteratedDeriv_one,first N k v.base h,
    second_order v,quadratic,show Nat.factorial 2 = 2 by decide,Nat.cast_ofNat]
  ring

lemma speed_bound (v : Control N k β h 1) : speed N k β h ≤ 4096 := by
  have e := v.log_disk.cost 2
  rw [Micro.coef,second_order v,norm_div,norm_mul,norm_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (nonneg v),Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/32),
    Complex.norm_natCast,show Nat.factorial 2 = 2 by decide,Nat.cast_ofNat] at e
  linarith

theorem Window.local_log (w₁ : Window lmt W k b g) (q : Family lmt W b L) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ 1/2 →
      ‖logTr (W i) k (b i) (g i) (↑((1:ℝ)/32)*z) -
        quadratic (speed (W i) k (b i) (g i)) (↑((1:ℝ)/32)*z)‖ < δ := by
  have y := remainder (F:=fun i => logTr (W i) k (b i) (g i)) (A:=fun _ => 1/32)
    ((w₁.control q).mono (fun i v => v.log_disk)) (fun _ h => w₁.higher q h) e
  filter_upwards [w₁.control q,y] with i v d z j
  rw [← evaluate v]
  exact d z j

#print axioms nonneg
#print axioms evaluate
#print axioms speed_bound
#print axioms Window.local_log
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
