import TiltSpin
import Mathlib.Analysis.Complex.LocallyUniformLimit
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open Vertices Gibbs MeasureTheory
variable {ι J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {V : Input ι α E ℂ} {P : Parameters} {v : α → ℂ}
  {N b : ℝ} {A : Conditioning.Cover ι J N} {z w : ℂ}
variable [Fintype ι] [LinearOrder ι]
open Finset

open Occurrence
variable [Countable α] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Countable α] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] [Fintype ι] [LinearOrder ι] in
lemma power_diff (m : α →₀ ℕ) : Differentiable ℂ (fun z => power (spin V v z) m) := by
  simp only [power,Finsupp.prod]
  exact Differentiable.fun_finsetProd (fun a _ => (spin_diff a).pow _)

def rooted (V : Input ι α E ℂ) (P : Parameters) (v : ℂ → α → ℂ)
    (x : ι) (z : ℂ) : ℂ :=
  ∑' m, Masked.values V P μ (v z) x m / (Activities.sites V.S m.support).card


lemma rooted_diff (r : Room P) (t : Local V P v A b)
    (dim : Module.finrank ℝ E = 3) (x : ι) :
    DifferentiableOn ℂ (rooted μ (amplified V) r.more (spin V v) x) (ball 0 5) := by
  let W := amplified V
  have g := (coefficients W r.more μ dim (amplified_row r t.row) r.slack (mem_univ x)).1
  let D (m : α →₀ ℕ) : ℂ := ((Activities.sites W.S m.support).card : ℂ)
  apply differentiableOn_tsum_of_summable_norm
    (F := fun m z => Masked.values W r.more μ (spin V v z) x m / D m)
    g _ isOpen_ball
  · intro m y hy
    have p : ‖y‖ ≤ 5 := by simpa [mem_ball] using (mem_ball.mp hy).le
    have k := (character (spin V v y) (spinning r t p).unit).le m
    simp only [D,Masked.values,norm_div,norm_mul,Complex.norm_natCast]
    by_cases e : (Activities.sites W.S m.support).card = 0
    · simp [e]
    have l : (1:ℝ) ≤ (Activities.sites W.S m.support).card :=
      by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    exact (div_le_self (by positivity) l).trans (mul_le_of_le_one_left (norm_nonneg _) k)
  · intro m
    exact (((power_diff m).mul_const _).div_const _).differentiableOn

end TiltDisk
end YMCS.SignedCover
end
