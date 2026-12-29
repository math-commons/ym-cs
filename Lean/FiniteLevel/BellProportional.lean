import BellConvert
/-!
# Transfer of a nondegenerate window and exact volume scaling of the variance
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

lemma Standard.shifted_chord (u : Standard lmt W k b) (q : Family lmt W b L)
    (v : Family lmt U b H) (x : ℝ) :
    Tendsto (fun i => Bell.chord (U i) k (b i) (x*standardStep (W i) k (b i)))
      lmt (𝓝 ((amount H / amount L) * (1/64 * x^2))) := by
  have j := (u.window.chord_limit q v x).add ((q.rate_limit v).mul (u.chord q x))
  rw [zero_add] at j
  exact j.congr fun _ => sub_add_cancel _ _

lemma Standard.adjusted (u : Standard lmt W k b) (q : Family lmt W b L)
    (v : Family lmt U b H) (e : 0 < a) (m : amount H/amount L*a^2 = 1) :
    Window lmt U k b (fun i => a*standardStep (W i) k (b i)) ∧
    Tendsto (fun i => speed (U i) k (b i) (a*standardStep (W i) k (b i))) lmt (𝓝 (1/64)) := by
  have j (x : ℝ) : Tendsto (fun i => Bell.chord (U i) k (b i)
      (x*(a*standardStep (W i) k (b i)))) lmt (𝓝 (1/64*x^2)) := by
    have h := u.shifted_chord q v (x*a)
    rw [show amount H / amount L * (1/64 * (x*a)^2) = 1/64*x^2 by
      linarith only [congrArg (fun t : ℝ => t*x^2) m]] at h
    simpa only [mul_assoc] using h
  have w : Window lmt U k b (fun i => a*standardStep (W i) k (b i)) := by
    refine ⟨u.window.step.mono fun _ t => mul_nonneg e.le t,?_,?_⟩
    · simpa only [mul_zero,mul_div_assoc] using u.window.scale.const_mul a
    exact fun x t => (j x).eventually (ge_mem_nhds (by linarith [sq_pos_of_pos t]))
  have z := (j 1).sub (w.real_chord v (r:=fun _ => 1) tendsto_const_nhds)
  refine ⟨w,?_⟩
  simpa only [one_pow,mul_one,one_mul,sub_sub_cancel,sub_zero] using z

theorem Standard.transfer (u : Standard lmt W k b) (q : Family lmt W b L)
    (v : Family lmt U b H) :
    Standard lmt U k b ∧
    Tendsto (fun i => fluctuation (U i) k (b i) / fluctuation (W i) k (b i))
      lmt (𝓝 (amount H/amount L)) := by
  let R := amount H/amount L
  have e : 0 < R := div_pos (amount_pos v.live) (amount_pos q.live)
  let a := 1/√R
  have l : 0 < a := by unfold a;positivity
  have h : R*a^2 = 1 := by
    unfold a
    rw [div_pow,Real.sq_sqrt e.le,one_pow,mul_one_div,div_self e.ne']
  obtain ⟨w,z⟩ := u.adjusted q v l h
  have f := z.const_mul (64*R)
  rw [show 64*R*(1/64) = R by ring] at f
  refine ⟨normalize v w z,f.congr' ?_⟩
  filter_upwards [u.positive] with i p
  have g := standard_speed p
  rw [speed] at g
  rw [speed,mul_pow,eq_div_iff p.ne']
  linear_combination
    64 * fluctuation (U i) k (b i) * (standardStep (W i) k (b i))^2 * fluctuation (W i) k (b i) * h +
    64 * fluctuation (U i) k (b i) * g

#print axioms Standard.shifted_chord
#print axioms Standard.adjusted
#print axioms Standard.transfer
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
