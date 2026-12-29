import LoopStepNearLimit
/-!
# Projection collisions vanish over every fixed block of levels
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
variable {η ρ : ℝ} {α : Type*} {f : Filter α} {T : α → ℕ → ℝ}

theorem Rec.moving (g : Rec η ρ) {M : ℝ} {d : α → ℕ} {r : α → ℝ}
    {w : ℕ → ℝ}
    (bd : ∀ᶠ x in f, ∀ i, 0 ≤ T x i ∧ T x i ≤ M)
    (src : Tendsto r f (𝓝 0)) (deep : Tendsto d f atTop)
    (rec : ∀ i, ∀ᶠ x in f, i < d x →
       T x i ≤ r x*w i + ρ * ∑ j ∈ range (d x-i-1), η^j * T x (i+1+j))
    (i : ℕ) : Tendsto (fun x => T x i) f (𝓝 0) := by
  apply g.vanish (a := fun x v => r x*w v) bd _ _ i
  · intro j
    simpa using src.mul_const (w j)
  · intro j
    filter_upwards [rec j,deep.eventually (eventually_gt_atTop j)] with x h e
    exact ⟨_,h e⟩

theorem Rec.lower_packet (g : Rec η ρ) {M : ℝ} {d : α → ℕ} {r : α → ℝ}
    {w : ℕ → ℝ}
    (bd : ∀ᶠ x in f, ∀ i, 0 ≤ T x i ∧ T x i ≤ M)
    (src : Tendsto r f (𝓝 0)) (deep : Tendsto d f atTop)
    (rec : ∀ i, ∀ᶠ x in f, i < d x →
       T x i ≤ r x*w i + ρ * ∑ j ∈ range (d x-i-1), η^j * T x (i+1+j))
    (S : Finset ℕ) : Tendsto (fun x => ∑ i ∈ S, T x i) f (𝓝 0) := by
  simpa using tendsto_finsetSum S (fun i _ => g.moving bd src deep rec i)

end Near
end Step

#print axioms Step.Near.Rec.moving
#print axioms Step.Near.Rec.lower_packet

end YMCS.Torus.WilsonLoop.Time
