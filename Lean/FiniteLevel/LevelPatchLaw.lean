import LevelNoiseShared
/-!
# Refreshing any fixed set of links preserves product Haar measure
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


def refresh (L : Finset (Place N)) (p : Field N × Field N) : Field N :=
  fun i => if i ∈ L then p.2 i else p.1 i

theorem measurable (L : Finset (Place N)) : Measurable (refresh L) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ L
  · simp only [refresh,h,↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_snd
  simp only [refresh,h,↓reduceIte]
  exact (measurable_pi_apply i).comp measurable_fst

theorem invariant (L : Finset (Place N)) :
    MeasurePreserving (refresh L) ((prior N).prod (prior N)) (prior N) := by
  unfold Torus.prior
  refine ⟨measurable L,(Measure.pi_eq ?_).symm⟩
  intro s hs
  let a := fun i => if i ∈ L then Set.univ else s i
  let b := fun i => if i ∈ L then s i else Set.univ
  have v : (refresh L) ⁻¹' Set.univ.pi s = (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext ⟨U,V⟩
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,forall_const]
    constructor
    · intro e
      constructor
      · intro i
        by_cases h : i ∈ L
        · simp [a,h]
        simpa [a,refresh,h] using e i
      intro i
      by_cases h : i ∈ L
      · simpa [b,refresh,h] using e i
      simp [b,h]
    rintro ⟨x,y⟩ i
    by_cases h : i ∈ L
    · simpa [refresh,b,h] using y i
    simpa [refresh,a,h] using x i
  rw [Measure.map_apply (measurable L) (MeasurableSet.univ_pi hs),v,Measure.prod_prod,
    Measure.pi_pi,Measure.pi_pi,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ L <;> simp [a,b,h]

end Patch

#print axioms Patch.measurable
#print axioms Patch.invariant

end YMCS.Level
