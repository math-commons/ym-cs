import BellStandard
/-!
# A positive limiting second coefficient allows normalization by the measured variance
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

lemma unit_conversion (e : 0 ≤ h) (d : 0 < speed N k x h) :
    0 < fluctuation N k x ∧
      1/8/√(speed N k x h) * h = standardStep N k x := by
  unfold speed at d
  have a := pos_of_mul_pos_right d (sq_nonneg _)
  have t := pos_of_mul_pos_left d a.le
  have z : 0 < h := e.lt_of_ne fun v => by rw [← v] at t;norm_num at t
  refine ⟨a,?_⟩
  rw [speed,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq e,standardStep,unitStep]
  field_simp

theorem normalize (q : Family lmt W b L) (u : Window lmt W k b g)
    (f : Tendsto (fun i => speed (W i) k (b i) (g i)) lmt (𝓝 (1/64))) :
    Standard lmt W k b := by
  let z := fun i => 1/8/√(speed (W i) k (b i) (g i))
  have m : Tendsto z lmt (𝓝 1) := by
    have d := (tendsto_const_nhds (x:=(1:ℝ)/8) (f:=lmt)).div f.sqrt
      (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 1/64)).ne'
    rw [show √((1:ℝ)/64) = 1/8 by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num,
      div_self (by norm_num : (1:ℝ)/8 ≠ 0)] at d
    exact d
  have r : ∀ᶠ i in lmt, 0 < fluctuation (W i) k (b i) ∧
      z i*g i = standardStep (W i) k (b i) := by
    filter_upwards [u.step,f.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with i a c
    exact unit_conversion a c
  refine ⟨r.mono fun _ a => a.1,r.mono fun _ a => div_nonneg (unit_pos a.1).le (by norm_num),?_,?_⟩
  · have v := m.mul u.scale
    rw [mul_zero] at v
    refine v.congr' ?_
    filter_upwards [r] with i a
    rw [← mul_div_assoc,a.2]
  intro x e
  have l := m.const_mul x
  rw [mul_one] at l
  have y := (u.real_chord q l).add (f.mul (l.pow 2))
  rw [zero_add] at y
  filter_upwards [r,y.eventually (ge_mem_nhds
    (show (1:ℝ)/64*x^2 < x^2/4 by linarith [sq_pos_of_pos e]))] with i a d
  simp only [sub_add_cancel,mul_assoc,a.2] at d
  exact d

#print axioms unit_conversion
#print axioms normalize
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
