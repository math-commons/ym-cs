import LoopStepNearStops
/-!
# A moving signed coefficient at a fixed two-stage stop
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Near
variable {α E : Type*} [NormedAddCommGroup E] {f : Filter α} {u v : α → E}
   {l c η : ℝ}

def rate (l η : ℝ) (j : ℕ) := (j+1:ℝ)/l^j+η^j

theorem rate_zero (hl : 1 < l) (he : 0 ≤ η) (hy : η < 1) :
    Tendsto (rate l η) atTop (𝓝 0) := by
  have k : Tendsto (fun j : ℕ => (1:ℝ)/l^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hl)
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hl
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one he hy
  unfold rate
  simpa [add_div] using (h.add k).add t

theorem stop_tail (hl : 1 < l) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun j : ℕ => C * Real.exp (-(c*l^j))) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt hl).const_mul_atTop hc
  simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).const_mul C

theorem signed (hl : 1 < l) (he : 0 ≤ η) (hy : η < 1) (hc : 0 < c)
    {C : ℝ} {V : ℕ → ℝ}
    (w : ∀ᶠ i : ℕ in atTop, ∀ᶠ j in atTop, ∃ r : α → ℝ,
      Tendsto r f (𝓝 0) ∧ ∀ᶠ x in f, ‖u x - v x‖ ≤
        C * Real.exp (-(c*l^i)) + V i * rate l η j + r x)
    {z : E} (a : Tendsto v f (𝓝 z)) :
    Tendsto u f (𝓝 z) := by
  apply through_stops (price := fun i j => V i * rate l η j) (stop_tail hl hc C) _ w a
  exact Eventually.of_forall fun i => by simpa using (rate_zero hl he hy).const_mul (V i)

end Near
end Step

#print axioms Step.Near.rate_zero
#print axioms Step.Near.stop_tail
#print axioms Step.Near.signed

end YMCS.Torus.WilsonLoop.Time
