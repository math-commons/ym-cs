import BellWick
/-!
# Wick approximation for all fixed signed powers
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

theorem Window.moments (w₁ : Window lmt W k b g) (q : Family lmt W b L) (d : ℕ) :
    Tendsto (fun i => expectation (N:=W i) (b i) k (fun U => atom k (b i) (g i) U ^ d)
      - wickMoment (speed (W i) k (b i) (g i)) d) lmt (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have f : 0 < (d.factorial:ℝ) := by positivity
  filter_upwards [w₁.approx q 1 (div_pos (half_pos e) f)] with i a
  have u := entire (W i) k (b i) (g i)
  have v := gaussian_entire (speed (W i) k (b i) (g i))
  have y := cauchy one_pos d (fun z _ => (u.sub v) z) (fun z m => (a z m).le)
  rw [iteratedDeriv_sub u.contDiff.contDiffAt v.contDiff.contDiffAt,tr,raw_deriv _ _ (cont _ _ _ _),
    gaussian_moment,one_pow,div_one,mul_div_cancel₀ _ f.ne'] at y
  rw [dist_zero_right]
  exact y.trans_lt (half_lt_self e)

#print axioms Window.moments
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
