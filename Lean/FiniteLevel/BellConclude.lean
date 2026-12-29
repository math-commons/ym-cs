import BellSelect
/-!
# Unit-variance Gaussian convergence on complex compact sets and all fixed moments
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

lemma scale_up (p : 0 < β) (d : 0 < fluctuation N k β) (z : ℂ) :
    tr N k β (unitStep N k β) z = tr N k β (standardStep N k β) (8*z) ∧
    gaussian 1 z = gaussian (speed N k β (standardStep N k β)) (8*z) := by
  constructor
  · rw [rewrite_tr _ _ p,rewrite_tr _ _ p,standardStep,Complex.ofReal_div,Complex.ofReal_ofNat]
    congr 1
    ring
  rw [standard_speed d,gaussian,gaussian,quadratic,quadratic,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  congr 1
  ring

variable (u : Standard lmt W k b) (q : Family lmt W b L)
include u q

theorem Standard.normal (t : ℝ) (e : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ t →
      ‖tr (W i) k (b i) (unitStep (W i) k (b i)) z - gaussian 1 z‖ < δ := by
  filter_upwards [q.good,u.positive,u.window.approx q (8*t) e] with i j d a z h
  obtain ⟨l,r⟩ := scale_up j.2.pos d z
  rw [l,r]
  apply a
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [h]

theorem Standard.zeros (t : ℝ) :
    ∀ᶠ i in lmt, ∀ s : ℂ, ‖s-b i‖ ≤ t * unitStep (W i) k (b i) → complexZ (W i) s k ≠ 0 := by
  filter_upwards [u.window.zeros q (8*t)] with i y s j
  apply y
  rw [standardStep]
  linarith only [j]

theorem Standard.moments (d : ℕ) :
    Tendsto (fun i => expectation (N:=W i) (b i) k (fun U =>
      atom k (b i) (unitStep (W i) k (b i)) U ^ d)) lmt (𝓝 (wickMoment 1 d)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have f : 0 < (d.factorial:ℝ) := by positivity
  filter_upwards [u.normal q 1 (div_pos (half_pos e) f)] with i a
  have w := entire (W i) k (b i) (unitStep (W i) k (b i))
  have v := gaussian_entire 1
  have y := cauchy one_pos d (fun z _ => (w.sub v) z) (fun z m => (a z m).le)
  rw [iteratedDeriv_sub w.contDiff.contDiffAt v.contDiff.contDiffAt,tr,raw_deriv _ _ (cont _ _ _ _),
    gaussian_moment,one_pow,div_one,mul_div_cancel₀ _ f.ne'] at y
  rw [dist_eq_norm]
  exact y.trans_lt (half_lt_self e)

#print axioms scale_up
#print axioms Standard.normal
#print axioms Standard.zeros
#print axioms Standard.moments
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
