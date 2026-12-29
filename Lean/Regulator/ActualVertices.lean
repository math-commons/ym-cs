import SupportRow
import PhysicalAllocation

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)


def slotOf (n : Slot l M →₀ ℕ) (j : Fin (deg n)) : Slot l M :=
  ((slots n).equivFin.symm j).val.1

lemma slot_mem (n : Slot l M →₀ ℕ) (j : Fin (deg n)) : slotOf n j ∈ n.support :=
  (mem_sigma.mp ((slots n).equivFin.symm j).property).1

lemma slot_surj (n : Slot l M →₀ ℕ) (x : Slot l M) (h : x ∈ n.support) :
    ∃ j, slotOf n j = x := by
  have t : (⟨x,0⟩ : Σ _ : Slot l M, ℕ) ∈ slots n :=
    mem_sigma.mpr ⟨h,mem_range.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))⟩
  refine ⟨(slots n).equivFin ⟨_,t⟩,?_⟩
  simp [slotOf]

def vertices : YMCS.Vertices.Input (Free l M) (Label l M) Colour.Triple ℂ where
  S a := supportAt a.val.2
  p := powerAt
  pos := power_pos
  d a := deg a.val.2
  extra a := (relations a).2
  loc a j := (slotOf a.val.2 j).1
  incl a j := mem_image_of_mem _ (slot_mem a.val.2 j)
  coord a j x := x (slotOf a.val.2 j).2
  meas _ _ := (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) _).measurable
  odd _ _ _ := rfl
  unit _ _ x := PiLp.norm_apply_le x _
  coeff := coefficient s G

lemma physical_vertices : Physical (vertices s G) := by
  intro a i h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨j,t⟩ := slot_surj a.val.2 x hx
  exact ⟨j,congrArg Prod.fst t⟩

lemma slot_product (n : Slot l M →₀ ℕ) (X : Modes l M) :
    (∏ j, (X (slotOf n j).1 (slotOf n j).2:ℂ)) =
      YMCS.Occurrence.power (fun i => X i.1 i.2) n := by
  let f (z : Σ _ : Slot l M, ℕ) := (X z.1.1 z.1.2:ℂ)
  rw [show (∏ j, (X (slotOf n j).1 (slotOf n j).2:ℂ)) =
      ∏ z ∈ slots n, f z from ((slots n).equivFin.symm.prod_comp
        (fun j => f j.val)).trans (prod_coe_sort _ f)]
  simp [f,slots,prod_sigma,YMCS.Occurrence.power,Finsupp.prod]


end
end YMCS.Torus.Vacuum.Slice
