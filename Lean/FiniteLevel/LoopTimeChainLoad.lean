import LoopTimeChainFlow
/-!
# Exact lifts of all previously constructed site operators and readings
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

variable (e : (u : Filter Index) ≤ tower)
include e

lemma of_local (v : Local) : ∃ x : Chain u, ∀ (C : Family) (l : ℕ) (i : Index),
    x.fn C l i = v.fn l i := by
  obtain ⟨y,s,p,rfl⟩ := v.predecessor
  let z := Delay.basic e s
  let x : Chain u := ⟨y,z,p,fun _ => [],Eventually.of_forall fun _ _ h => by cases h⟩
  refine ⟨x,fun C l i => ?_⟩
  change tr (ticks s i.2) (read (C i) [] * y.fn l i) = _
  rw [show read (C i) [] = 1 from rfl,one_mul,Local.later_fn]
  rfl

omit e in
lemma blank (l : ℕ) (i : Index) : (Local.basic InfiniteBox.empty).fn l i = 1 := by
  funext U
  simp only [Local.fn,Local.basic,InfiniteBox.empty,entry,Finset.univ_eq_empty,prod_empty,
    Pi.one_apply]

omit e in
lemma upper_date (x : History) : ∃ d : ℝ≥0, 0 < d ∧ ∀ t ∈ x.word, t.1 < (d:ℝ) := by
  have h : ∀ᶠ d in atTop, ∀ t ∈ x.word.toFinset, t.1 < d :=
    (eventually_all_finset _).mpr fun _ _ => eventually_gt_atTop _
  obtain ⟨d,a,p⟩ := (h.and (eventually_gt_atTop 0)).exists
  exact ⟨⟨d,p.le⟩,p,fun t k => a t (List.mem_toFinset.mpr k)⟩

variable (a : Law l μ u C Q₀ S)
include a

lemma of_history (x : History) :
    ∃ y : Chain u, ∀ i, y.fn C l i = read (C i) (stamped C i x) := by
  obtain ⟨d,p,q⟩ := upper_date x
  let z := Delay.basic e d
  let w := fun i => move (-z.tick i) (stamped C i x)
  have r : ∀ᶠ i in (u : Filter Index), Fits (w i) (z.tick i) := by
    have t : ∀ᶠ i in (u : Filter Index), ∀ j ∈ x.word.toFinset,
        (experiment C).symClock i j.1 < z.tick i := by
      apply (eventually_all_finset _).mpr
      intro j b
      have h := Tendsto.eventually_lt (a.timed.grows.odd_at j.1)
        (z.at_time C) (q j (List.mem_toFinset.mp b))
      filter_upwards [h,a.timed.grows.pos] with i y v
      exact_mod_cast (mul_lt_mul_iff_right₀ v).mp y
    filter_upwards [t,a.timed.grows.front x.forward] with i v h j b
    obtain ⟨k,f,rfl⟩ := List.mem_map.mp b
    have r := h k f
    obtain ⟨n,g,rfl⟩ := List.mem_map.mp f
    have s := v _ (List.mem_toFinset.mpr g)
    dsimp only at r ⊢
    omega
  refine ⟨⟨Local.basic InfiniteBox.empty,z,p,w,r⟩,fun i => ?_⟩
  change tr (z.tick i) (read _ _ * (Local.basic InfiniteBox.empty).fn l i) = _
  rw [blank,mul_one,as_read]
  unfold w
  rw [move_move,neg_add_cancel,move_zero]

theorem of_panel (z : Panel.Labelled) :
    ∃ y : Chain u, ∀ i, y.fn C l i = Panel.between C l i z := by
  obtain ⟨d,x⟩ := z
  induction d with
  | nil =>
    cases x with
    | inl v =>
      obtain ⟨y,h⟩ := of_local e v
      exact ⟨y,h C l⟩
    | inr w => exact of_history e a w
  | cons j d h =>
    obtain ⟨y,p⟩ := h
    refine ⟨y.insert j,fun i => ?_⟩
    rw [Chain.insert_fn,p]
    rfl

end Chains
end Mixed

#print axioms Mixed.Chains.of_local
#print axioms Mixed.Chains.blank
#print axioms Mixed.Chains.upper_date
#print axioms Mixed.Chains.of_history
#print axioms Mixed.Chains.of_panel

end YMCS.Torus.WilsonLoop.Time
