import LoopTimeAuxCCPrice
/-!
# The exact small-window modulus equals the lost endpoint mass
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Beam
open scoped Polynomial BoundedContinuousFunction

variable {μ ν : FiniteMeasure Band}

variable {m : ℕ → ℕ} {a : ℕ → ℝ} (B : ∀ i, Cube (m i)) {φ : ℕ → ℕ}
    {τ : Beam.Label → FiniteMeasure Band}

variable (y : Beam.Label)

variable {L : ℝ} (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop)
include z b u w

lemma window_of_contact
    (h : heat (τ y) 0 - (τ y : Measure Band).real Beam.live ≤ L) :
    SmallWindow B a φ y L := by
  intro ε he
  have r := ((tendsto_const_nhds (x:=heat (τ y) 0)).sub (positive_edge (τ y))).max
    (tendsto_const_nhds (x:=0))
  rw [max_eq_left (sub_nonneg.mpr (live_le (τ y)))] at r
  have k : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,p,g⟩ := (k.and (r.eventually (gt_mem_nhds (h.trans_lt (lt_add_of_pos_right _ he))))).exists
  refine ⟨t/2,by positivity,?_⟩
  filter_upwards [(window_limit B y z b u w p).eventually (gt_mem_nhds g),
    (u.comp z.increasing.tendsto_atTop).eventually (gt_mem_nhds (show 0 < t/2 by positivity)),
    (w.comp z.increasing.tendsto_atTop).eventually (eventually_ge_atTop t)] with i q v d
  exact fun j s => (by_window _ (b (φ i)) d p v j s).trans q.le

lemma contact_of_window (h : SmallWindow B a φ y L) :
    heat (τ y) 0 - (τ y : Measure Band).real Beam.live ≤ L := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨δ,d,g⟩ := h ε he
  refine le_of_tendsto ((tendsto_const_nhds (x:=heat (τ y) 0)).sub (positive_edge (τ y))) ?_
  have k : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [k,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds d)] with t p v
  refine le_of_tendsto ((z.at_zero y).sub (z.rounded_limit B b u w y p)) ?_
  filter_upwards [g,(w.comp z.increasing.tendsto_atTop).eventually
    (eventually_ge_atTop t)] with i q m
  have j := q _ ((Beam.steps (b (φ i)) p m).2.trans v)
  linarith only [(abs_le.mp j).1]

end Aux
end Charge

#print axioms Charge.Aux.window_of_contact
#print axioms Charge.Aux.contact_of_window

end YMCS.Torus.WilsonLoop.Time
