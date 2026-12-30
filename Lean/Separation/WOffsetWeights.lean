import WOffsetStable
import WilsonSpaceTailMass
/-! Positive near-zero windows and the Riemann sum of a fixed continuous response. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

def weight (f : Bump) (N : Shape) (y : Plane.Base N) :=
  f.price N y / f.total N

lemma weights_good (r : RefinesSpace M) {f : Bump} (m : 0 < f.mass) :
    ∀ᶠ i in atTop, (∀ v, 0 ≤ weight f (M i) v) ∧ ∑ v, weight f (M i) v = 1 := by
  filter_upwards [(f.mass_limit r).eventually (lt_mem_nhds m)] with i e
  refine ⟨fun v => div_nonneg (f.price_nonneg _ _) e.le,?_⟩
  simp only [weight,← sum_div]
  exact div_self e.ne'

lemma weights_small :
    ∃ f : ℕ → Bump, (∀ j, 0 < (f j).mass) ∧
      ∀ (M : ℕ → Shape) (v : ∀ i, Plane.Base (M i)),
      (∀ i, weight (f i) (M i) (v i) ≠ 0) →
        Tendsto (fun i => chart (M i) (v i)) atTop (𝓝 0) := by
  have l (j : ℕ) : Metric.ball (0:Area) (1/((j:ℝ)+1)) ∈ 𝓝 (0:Area) :=
    Metric.ball_mem_nhds _ (by positivity)
  choose f a b using fun j => Bump.near (l j)
  refine ⟨f,a,?_⟩
  intro M v p
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro i
  refine le_of_not_gt fun n => p i ?_
  have z := b i (chart _ (v i)) (fun h => (not_lt_of_ge n.le) (Metric.mem_ball.mp h))
  simp [weight,Bump.price,z]

lemma price_quad (r : RefinesSpace M) {C : Area → ℂ} (c : Continuous C) (f : Bump) :
    Tendsto (fun i => ∑ y, (f.price (M i) y:ℂ)*C (chart (M i) y)) atTop
      (𝓝 (∫ y, (f.fn y:ℂ)*C y ∂areaLaw)) := by
  let g : C(Area,ℂ) := ⟨fun y => (f.fn y:ℂ)*C y,
    (Complex.continuous_ofReal.comp f.cont).mul c⟩
  refine (avg_limit r g).congr fun i => ?_
  apply sum_congr rfl
  intro y _
  rw [add_zero,Bump.price,Complex.ofReal_div,Complex.ofReal_natCast]
  change (f.fn (chart _ y):ℂ) * C _ / _ = _
  ring

#print axioms weights_small
#print axioms price_quad

end YMCS.Torus.WilsonLoop.Time.Separation
