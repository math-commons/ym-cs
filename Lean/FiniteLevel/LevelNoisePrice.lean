import LevelNoiseSpike
/-!
# Mismatch is exponentially rare uniformly in every box in the comparison
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}

open YMCS.Contour Slice Cells Prediction Forest
open scoped ENNReal
namespace Noise
variable {t ρ : ℝ}


theorem rare {C : ℝ} (h : 0 < ρ) (p : 0 < C) :
    ∀ᶠ t : ℝ in atTop, ∀ M : Shape, (Fintype.card (Site M × Axis):ℝ) ≤ C*t^3 →
      (law M t).real (failure M ρ) ≤ exp (-(t*ρ/4)) := by
  obtain ⟨D,d,u⟩ := uniform_noise
  filter_upwards [eventually_ge_atTop 1,SiteCut.Positive.space (mul_pos p d) h] with t ht v
  have z : 0 < t := zero_lt_one.trans_le ht
  intro M a
  refine (spikes M ρ z.le).trans ?_
  rw [noiseCost,← count_link]
  have e : (Fintype.card (Site M × Axis):ℝ) * (normal (t/2)/normal t) ≤ exp (t*ρ/4) := by
    refine (mul_le_mul a (u t ht)
      (div_pos (normal_pos _) (normal_pos _)).le (by positivity)).trans ?_
    linarith only [v,show 0 ≤ C*D*t^3 by positivity]
  refine (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans ?_
  rw [← exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

theorem thermal {r : ℝ} (h : 0 < ρ) (b : π*δ ≤ 1) (w : π*δ ≤ SiteCut.Positive.allowance r) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid A δ k m, ∀ s, faces s ≤ 648 → ∀ j,
      let N := site g.scheme s j
      let x := betaAt g.scheme j
      (law N x).real (failure N ρ) ≤ exp (-(x*ρ/4)) := by
  obtain ⟨t,e⟩ := eventually_atTop.1 (rare h (by norm_num : (0:ℝ)<648))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop t)]
    with k hk
  intro g s a j
  obtain ⟨v,_,z⟩ := priced g b w j
  apply e _ (le_trans hk v)
  change (Fintype.card (SiteCut.Place (site g.scheme s j)):ℝ) ≤ _
  rw [face_count]
  exact mul_le_mul a (pow_le_pow_left₀ (by positivity) z _) (by positivity) (by norm_num)

end Noise

#print axioms Noise.rare
#print axioms Noise.thermal

end YMCS.Level
