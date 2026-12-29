import InteractionRows

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)} {V : Field M}
    {τ : ℝ} (W : Form (bare l M τ energy V U))

variable {z : ℝ} (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1)


def test (G : RootIndex l M → HighSeries l M) (t : ℝ)
    (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1) :=
  ∑ i, (↑(t^surplus i):ℂ)⁻¹ * evaluate (unitPoint u h) (G i)

include h in
theorem build_value {L : Origin l M → HighSeries l M} (a : Expansion s W τ z V U L)
    {k : ℤ} {D : Site (fine l M) → HighSeries l M} (b : Relative W s U k z D)
    (c : Controls m H W) (p : 0 ≤ z) (hz : z ≤ allowed s)
    {β t : ℝ} (ht : 0 < t) (hb : OutputUnits β l t) :
    Complex.exp (test (build s W z L D) t u h) =
      varying W (density β k) t (sourceX (s.σ*z) t u) := by
  rw [test,Fintype.sum_sum_type]
  conv_lhs => arg 1; rhs; rw [Fintype.sum_sum_type]
  simp only [build,surplus,Sum.elim_inl,Sum.elim_inr,pow_zero,Complex.ofReal_one,inv_one,
    one_mul,map_smul,Complex.real_smul,← mul_sum,Complex.exp_add]
  rw [det_change s W u h b,jac_change s W u h c p hz]
  rw [← mul_assoc (↑(t^2):ℂ)⁻¹,show (↑(t^2):ℂ)⁻¹ * ↑(-1:ℝ) = Complex.ofReal (-(t^2)⁻¹) by simp,
    classical_factor s W u h a ht hb]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,varying,density,source_move W u _ ht,shifted]
  rw [mul_div_mul_comm]
  ring

structure Represents (s : Scale l m H) (W : Form (bare l M τ energy V U)) (β : ℝ) (k : ℤ)
    (z : ℝ) (G : RootIndex l M → HighSeries l M) : Prop where
  bound : Anchored s (dataPrice s τ k z) G
  regular : determinant k U ≠ 0
  exact_value : ∀ (t : ℝ), 0 < t → OutputUnits β l t →
    ∀ (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1),
      Complex.exp (test G t u h) = varying W (density β k) t (sourceX (s.σ*z) t u)

theorem high_interaction (β : ℝ) (k : ℤ) (b : Controls m H W) (c : Small s.η U)
    {η : ℝ} (g : ChartSize s.ρ η) (e : Small η V)
    (p : 0 ≤ z) (hz : z ≤ allowed s) :
    ∃ G, Represents s W β k z G := by
  have a := first_range W
  have i := hz.trans (min_le_left _ _)
  obtain ⟨L,d⟩ := classical_expansion W s b a c g e p i τ
  obtain ⟨D,t⟩ := high_ratio W s b a c k p i
  refine ⟨build s W z L D,build_bound s W d t b p hz,(t.exact_value 0 (by simp)).1,?_⟩
  exact fun _ ht hβ v hv => build_value s W v hv d t b p hz ht hβ


end
end YMCS.Torus.Vacuum.Slice
