import LevelPatchBall
/-!
# Localizing the exceptional integral at a maximizing plaquette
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

open YMCS.Contour Slice Cells Forest
open SiteCut (Place mark mark_cont)
open scoped ENNReal
namespace Patch
variable {u c p w : ℝ} {L : Finset (Place N)}


def top (e : Place N) := {U : Field N | ∀ j, mark true j U ≤ mark true e U}
def item (S : Set (Field N)) (I : Laws N) (e : Place N) :=
  (S ∩ top e).indicator (fun U => ‖I.a U‖)

lemma top_meas (e : Place N) : MeasurableSet (top e) := by
  simp only [top,Set.setOf_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (mark_cont true j).measurable (mark_cont true e).measurable

lemma item_int (m : MeasurableSet S) (I : Laws N) (e : Place N) :
    Integrable (item S I e) (prior N) := I.ia.norm.indicator (m.inter (top_meas e))

theorem sum_items (S : Set (Field N)) (I : Laws N) (U : Field N) :
    S.indicator (fun U => ‖I.a U‖) U ≤ ∑ e, item S I e U := by
  have nn (e : Place N) : 0 ≤ item S I e U :=
    Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  by_cases h : U ∈ S
  · obtain ⟨e,v,t⟩ := exists_max_image univ (fun j : Place N => mark true j U) univ_nonempty
    have p : U ∈ S ∩ top e := ⟨h,fun j => t j (mem_univ j)⟩
    have a := single_le_sum (s:=univ) (f:=fun j => item S I j U) (fun j _ => nn j) v
    rw [Set.indicator_of_mem h]
    rwa [item,Set.indicator_of_mem p] at a
  rw [Set.indicator_of_notMem h]
  exact sum_nonneg fun j _ => nn j

theorem price (h : 0 < w) (v : w ≤ 1) (m : ℕ) : 0 < smallMass (w^2) ^ m := by
  obtain ⟨d,g,p⟩ := small_lower
  exact pow_pos (lt_of_lt_of_le (by positivity) (p w h v)) _

end Patch

#print axioms Patch.top_meas
#print axioms Patch.item_int
#print axioms Patch.sum_items
#print axioms Patch.price

end YMCS.Level
