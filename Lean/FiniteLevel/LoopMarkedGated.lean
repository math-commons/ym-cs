import LoopMarkedKnob

/-!
# Uniform spatial price of the complete logarithmic change under an auxiliary multiplier
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.Occurrence YMCS.AbsoluteSeries YMCS.LocalRoot YMCS.RootError
variable {ι α J Y : Type} [LinearOrder ι] [Fintype ι]
    [Countable α] [PseudoMetricSpace Y] [Finite Y]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (x : ι) (a : α → J →₀ ℕ)
    {σ ε : ℝ} {D : α → ℝ} {v w : α → ℂ}
    {p : ι → Y} {q : J → Y} {L : α → Finset Y}
    (r : Row V P) (sl : P.t < P.u)



variable (R : α → Prop) (z : ℂ)
def extra (v w : α → ℂ) (m : α →₀ ℕ) :=
  earn z (hits R m) * delta V P x v w m

def gain (v w : α → ℂ) (y : J → ℂ) :=
  gapLog V P x a (gate R z v) y - gapLog V P x a (gate R z w) y

include r sl
theorem extra_sum (hz : ‖z‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (y : J → ℂ) (hy : ∀ j, ‖y j‖ ≤ 1) :
    HasSum (fun m => Occurrence.power y (Background.total a m) * extra V P x R z v w m)
      (gain V P x a R z v w y - gain V P x a R 0 v w y) := by
  have h (u : ℂ) (hu : ‖u‖ ≤ 1) := gap_expansion V P x a r sl
    (fun i => (gate_bound R u v hu i).trans (hv i))
    (fun i => (gate_bound R u w hu i).trans (hw i)) y hy
  refine ((h z hz).sub (h 0 (by simp))).congr_fun ?_
  intro m
  simp only [extra,delta,gate_power,earn]
  ring

theorem extra_price (hσ : 0 ≤ σ) (g : Geometry V.S p L x v w D 0)
    (c : Change v w D σ ε) (inc : ∀ i, ∀ j ∈ (a i).support, q j ∈ L i) (hz : ‖z‖ ≤ 1) :
    ∃ T : AbsoluteSeries.A (J →₀ ℕ),
      SpatialCost.cost (anchor q hσ (p x)) T ≤ ‖z‖ * ε * (P.t / P.u)^2 ∧
      ∀ y : J → ℂ, ∀ hy : ∀ j, ‖y j‖ ≤ 1, Evaluation.test (character y hy) T =
        gain V P x a R z v w y - gain V P x a R 0 v w y := by
  obtain ⟨s,b,_⟩ := coefficients V P volume Slice.triple_dim r sl (mem_univ x)
  have t (m : α →₀ ℕ) : ‖extra V P x R z v w m‖ * Real.exp (σ * spread p L x m) ≤
      ‖z‖ * ε * ‖coeff V P volume univ x m‖ := by
    rw [extra,norm_mul,mul_assoc,mul_assoc]
    exact mul_le_mul (earn_bound z hz _) (gap_term V P x r sl hσ g c m)
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
  have big := s.mul_left (‖z‖ * ε)
  have small := Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    t big
  have k := small.tsum_le_tsum t big
  rw [tsum_mul_left] at k
  obtain ⟨T,h,y⟩ := Background.group a inc p x hσ (extra V P x R z v w) small.hasSum
  refine ⟨T,h.trans (k.trans (mul_le_mul_of_nonneg_left b (mul_nonneg (norm_nonneg _) c.nn))),?_⟩
  obtain ⟨hv,hw⟩ := disk c hσ g.nn
  exact fun u hu => (y u hu).unique (extra_sum V P x a r sl R z hz hv hw u hu)

#print axioms extra_sum
#print axioms extra_price
end YMCS.Torus.WilsonLoop.Marked
