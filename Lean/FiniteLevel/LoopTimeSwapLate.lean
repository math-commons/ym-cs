import LoopTimeSwapMeasured
/-!
# A single endpoint constant for every history ending in the given clover test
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Swap
open LengthChange (Port rect)
open BoxControl (cut)
open InfiniteBox (large)
open Padding (Together)
open Chains (Chain Delay)
variable {a b r s t n m : ℕ}

variable (h : Scalar l r) (e : (u : Filter Index) ≤ tower)
variable (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (C : Family)

include h e prep

lemma mass_bound (v : Local) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ x : Chain u, x.final = v → ∀ᶠ i in (u : Filter Index), ∀ p, mass x C l i p ≤ M := by
  obtain ⟨_,M,k,t⟩ := Rectangle.frame h e prep v
  refine ⟨M,k,?_⟩
  rintro x rfl
  filter_upwards [t,x.valid,x.delay.nonneg,Rectangle.quarter_date prep x.delay] with i a f d y p
  exact (a p).link (back C i) f d (y p)

theorem late (v : Local) : ∃ D : ℝ, ∀ x : Chain u, x.final = v →
    ∀ᶠ i in (u : Filter Index),
      secondDifference (row x C l i) (2*i.1) ≤ D * Real.exp (-μ)^(2*i.1) := by
  obtain ⟨B,g⟩ := prep.cost
  obtain ⟨M,_,a⟩ := mass_bound h e prep C v
  refine ⟨max B 0 * M,?_⟩
  rintro x rfl
  filter_upwards [g,prep.larger.eventually (eventually_gt_atTop 0),
    fits x prep,together x e prep,a x rfl] with i j p q t y
  have c : bill l i.1 i.2 ≤ max B 0 * Real.exp (-μ)^(2*i.1) :=
    bill_unweight (j.trans (le_max_left _ _))
  refine (measured x C l i p q t).trans ?_
  rw [mul_right_comm (max B 0) M]
  exact mul_le_mul c (y p) (abs_nonneg _) (by positivity)

end Swap
end Mixed

#print axioms Mixed.Swap.mass_bound
#print axioms Mixed.Swap.late

end YMCS.Torus.WilsonLoop.Time
