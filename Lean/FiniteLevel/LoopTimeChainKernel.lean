import LoopTimeChainWord
/-!
# Simultaneous mixed limits and orbit bounds determined solely by the final clover word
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

namespace Chains
open Corridor

def observed (C : Family) (l : ℕ) (i : Index) (x y : Chain u) :=
  site l i (x.fn C l i) (y.fn C l i)

structure Kernel (l : ℕ) (u : Ultrafilter Index) (C : Family) where
  val : Chain u → Chain u → ℂ
  limit : ∀ x y, Tendsto (fun i => observed C l i x y) u (𝓝 (val x y))
  positive : ∀ {ι : Type} [Fintype ι] (v : ι → Chain u),
    LinkRP.formPositive (fun x y => val (v y) (v x))
  contract : ∀ {ι : Type} [Fintype ι] (v : ι → Chain u) (j : ℕ),
    LinkRP.formPositive (fun x y => val (v y) (v x) -
      val ((v y).insert j) ((v x).insert j))
  bounded : ∀ v : Local, ∃ M : ℝ, ∀ x : Chain u, x.final = v → (val x x).re ≤ M


variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

lemma control (v : Local) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : Chain u, x.final = v → ∀ᶠ i in (u : Filter Index),
      Safe (x.fn C l i) ∧ (observed C l i x x).re ≤ M := by
  obtain ⟨M,p,h⟩ := all_tapes e a v
  refine ⟨M,p,fun x r => ?_⟩
  filter_upwards [h,x.valid,x.delay.nonneg,
    fits_quarter a.timed.grows (x.delay.at_time C)] with i b t q d
  subst v
  exact b (C i) _ _ t q d

lemma early (x : Chain u) : ∀ᶠ i in (u : Filter Index), Safe (x.fn C l i) := by
  obtain ⟨_,_,p⟩ := control e a x.final
  exact (p x rfl).mono fun _ h => h.1

variable {ι : Type} [Fintype ι]

lemma positive (v : ι → Chain u) :
    ∀ᶠ i in (u : Filter Index), LinkRP.formPositive (fun x y => observed C l i (v y) (v x)) := by
  filter_upwards [a.timed.grows.thermal,eventually_all.mpr fun j => early e a (v j)] with i h q
  exact site_positive h (fun j => (v j).fn C l i) q

lemma contract (v : ι → Chain u) (j : ℕ) :
    ∀ᶠ i in (u : Filter Index), LinkRP.formPositive (fun x y =>
      observed C l i (v y) (v x) - observed C l i ((v y).insert j) ((v x).insert j)) := by
  filter_upwards [a.timed.grows.thermal,eventually_all.mpr fun k => early e a (v k)] with i h q
  simp only [observed,Chain.insert_fn]
  exact site_contract h (fun k => (v k).fn C l i) q (C i j)

theorem obs_limit (x y : Chain u) : ∃ z, Tendsto (fun i => observed C l i x y) u (𝓝 z) := by
  obtain ⟨B,_,p⟩ := control e a x.final
  obtain ⟨D,_,q⟩ := control e a y.final
  refine bounded_limit (U:=u) (B:=Real.sqrt (D*B)) ?_
  filter_upwards [p x rfl,q y rfl,positive e a ![y,x]] with i k h t
  apply Real.le_sqrt_of_sq_le
  have v := (Complex.nonneg_iff.mp (LinkRP.diag_pos t 1)).1
  have w := (Complex.nonneg_iff.mp (LinkRP.diag_pos t 0)).1
  exact (LinkRP.schwarz t 0 1).trans (mul_le_mul h.2 k.2 v (w.trans h.2))

theorem kernel : Nonempty (Kernel l u C) := by
  choose K p using obs_limit e a
  refine ⟨K,p,fun v => ?_,fun v j => ?_,fun v => ?_⟩
  · exact Grid.closed_form (positive e a v) fun _ _ => p _ _
  · exact Grid.closed_form (contract e a v j) fun _ _ => (p _ _).sub (p _ _)
  obtain ⟨B,_,h⟩ := control e a v
  exact ⟨B,fun x r => le_of_tendsto ((Complex.continuous_re.tendsto _).comp (p x x))
    ((h x r).mono fun _ k => k.2)⟩

end Chains
end Mixed

#print axioms Mixed.Chains.control
#print axioms Mixed.Chains.early
#print axioms Mixed.Chains.positive
#print axioms Mixed.Chains.contract
#print axioms Mixed.Chains.obs_limit
#print axioms Mixed.Chains.kernel

end YMCS.Torus.WilsonLoop.Time
