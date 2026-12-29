import HomogeneousTest
import LevelSeries
import TrialContact

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly
variable {J : Type} [Fintype J] (F : Series J)

variable (a : ∀ᶠ u : J → ℝ in 𝓝 0, ∀ hu : Box u, evaluate (unitPoint u hu) F = 0)

include a in
lemma germ_degree (d : ℕ) (u : J → ℝ) (hu : Box u) :
    evaluateReal (degreePart d F) u = 0 := by
  let G : Unit → Series J := fun _ => F
  have z : Tendsto (fun t : ℝ => SeriesGradient.total G (t • u)/(t:ℂ)^d)
      (𝓝[≠] 0) (𝓝 0) := by
    have p := tendsto_nhdsWithin_of_tendsto_nhds (s := ({(0:ℝ)}ᶜ)) (line_tends u)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [p.eventually a,p.eventually boxes] with t f g
    simp [SeriesGradient.total,G,eval_eq _ _ g,f g]
  simpa [SeriesGradient.total,G] using Jet.read_leading G u hu z

include a in
theorem germ_zero : F = 0 := by
  apply same
  intro m
  rw [← polynomial_entry,polynomial_zero F _ (germ_degree F a _)]
  rw [← UniformSpace.Completion.coe_zero,AbsoluteSeries.read]
  simp

theorem germ_ext (G : Series J)
    (e : ∀ᶠ u : J → ℝ in 𝓝 0, ∀ hu : Box u,
      evaluate (unitPoint u hu) F = evaluate (unitPoint u hu) G) : F = G := by
  apply sub_eq_zero.mp
  apply germ_zero
  filter_upwards [e] with u f hu
  rw [map_sub,f hu,sub_self]

theorem germ_real :
    (∀ᶠ u : J → ℝ in 𝓝 0, ∀ hu : Box u,
      star (evaluate (unitPoint u hu) F) = evaluate (unitPoint u hu) F) →
    Torus.WilsonFree.reflected F = F := fun hp => germ_ext _ _ (hp.mono fun u f hu => (Torus.WilsonFree.reflect_eval _ (Torus.WilsonFree.unit_real u hu) _).trans (f hu))

end
end YMCS.Degrees
