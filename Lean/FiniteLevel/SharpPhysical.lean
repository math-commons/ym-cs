import SharpHistory
/-!
# A macroscopic period provides the required volume at physical coupling
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
open LatticePaths Torus.Vacuum Bridge Torus.WilsonLoop.Average
open scoped Matrix.Norms.L2Operator
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N}

variable {t : Stamp N} {L : List (Layer N 2)}

namespace Sharp
open LocalDet Vacuum.Forest
variable {c D : ℝ} {A B : Layer N i}

variable {I : Type} {G : Time.Grid I} {W : I → Shape} {b : I → ℝ} {f : Filter I}

lemma axis_volume (N : Shape) (i : Axis) : ((N i).val:ℝ) ≤ BulkFree.volume N := by
  have r : Function.Injective (fun t : ZMod (N i).val => (Pi.single i t : Site N)) := by
    intro a b h
    simpa using congrFun h i
  have e := Fintype.card_le_of_injective _ r
  rw [ZMod.card] at e
  unfold BulkFree.volume
  exact_mod_cast e

theorem physical (i : Axis) (g : Tendsto b f atTop) {u : ℝ} (a : 0 < u)
    (h : ∀ᶠ j in f, u * b j ≤ ((W j i).val:ℝ)) : Room W b f := by
  have l : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [h,g.eventually (eventually_gt_atTop 0),g.eventually (l.eventually
    (ge_mem_nhds a))] with j q t w
  exact ((div_le_iff₀ t).mp w).trans (q.trans (axis_volume _ _))

theorem thermal (h : G.Grows f) {C : ℝ} (e : ∀ᶠ j in f, G.mesh j * G.beta j ≤ C) :
    Room G.box G.beta f := by
  filter_upwards [h.long.eventually (eventually_ge_atTop C),e,h.thermal,h.pos]
    with j l u w q
  refine (Real.log_le_self (zero_le_one.trans w)).trans ?_
  exact (le_of_mul_le_mul_left (u.trans l) q).trans (axis_volume _ _)

#print axioms axis_volume
#print axioms physical
#print axioms thermal

end Sharp
end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
