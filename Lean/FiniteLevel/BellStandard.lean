import BellUnit
import BellCommon
/-!
# The measured standard deviation selects a window with fixed second coefficient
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

def standardStep (N : Shape) (k : ℤ) (β : ℝ) := unitStep N k β / 8

structure Standard (lmt : Filter I) (W : I → Shape) (k : ℤ) (b : I → ℝ) : Prop where
  positive : ∀ᶠ i in lmt, 0 < fluctuation (W i) k (b i)
  window : Window lmt W k b (fun i => standardStep (W i) k (b i))

lemma standard_speed (p : 0 < fluctuation N k x) :
    speed N k x (standardStep N k x) = 1/64 := by
  rw [speed,standardStep]
  linarith only [unit_speed p]

theorem standard_of_summit (q : Family lmt W b L)
    (t : ∀ᶠ i in lmt, Summit (W i) k (g i) D (b i)) : Standard lmt W k b := by
  have h := (Real.tendsto_sqrt_atTop.comp q.large).const_div_atTop (√(spend k D))
  have d : ∀ᶠ i in lmt, 0 < fluctuation (W i) k (b i) := t.mono fun _ r => r.positive.2
  have v : ∀ᶠ i in lmt, 0 ≤ standardStep (W i) k (b i) :=
    d.mono fun _ a => div_nonneg (unit_pos a).le (by norm_num)
  refine ⟨d,v,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · filter_upwards [v,q.good] with i y e
      exact div_nonneg y e.2.pos.le
    filter_upwards [t,d,q.good] with i a j e
    exact (div_le_div_of_nonneg_right
      (div_le_self (unit_pos j).le (show (1:ℝ) ≤ 8 by norm_num)) e.2.pos.le).trans a.step_ratio
  intro R r
  have y := h.const_mul R
  rw [mul_zero] at y
  filter_upwards [t,y.eventually (ge_mem_nhds one_pos)] with i a j
  exact a.foothold r j

lemma Standard.chord (m : Standard lmt W k b) (q : Family lmt W b L) (x : ℝ) :
    Tendsto (fun i => Bell.chord (W i) k (b i) (x*standardStep (W i) k (b i)))
      lmt (𝓝 ((1/64)*x^2)) := by
  have y := (m.window.real_chord q (r:=fun _ => x) tendsto_const_nhds).add_const (1/64*x^2)
  rw [zero_add] at y
  refine y.congr' ?_
  filter_upwards [m.positive] with i v
  rw [standard_speed v,sub_add_cancel]

#print axioms standard_speed
#print axioms standard_of_summit
#print axioms Standard.chord
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
