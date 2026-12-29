import LevelPatchResample
/-!
# Uniform conditional mass of a product neighborhood on the refreshed links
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


def centered (L : Finset (Place N)) (w : ℝ) :=
  Set.univ.pi (fun e => if e ∈ L then smallSet w else Set.univ)

def near (L : Finset (Place N)) (w : ℝ) (W : Field N) :=
  (fun V => V * W⁻¹) ⁻¹' centered L w

theorem center_meas (L : Finset (Place N)) (w : ℝ) : MeasurableSet (centered L w) := by
  apply MeasurableSet.univ_pi
  intro i
  by_cases h : i ∈ L <;> simp only [h,↓reduceIte]
  · exact small_meas w
  exact MeasurableSet.univ

theorem center_mass (L : Finset (Place N)) (w : ℝ) :
    (prior N).real (centered L w) = smallMass w ^ L.card := by
  unfold Measure.real Torus.prior centered
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  have a (e : Place N) :
      (haar (if e ∈ L then smallSet w else Set.univ)).toReal =
      if e ∈ L then smallMass w else 1 := by
    by_cases h : e ∈ L <;> simp [h,smallMass,Measure.real]
  simp only [a]
  rw [← prod_filter]
  simp

theorem neighborhood (L : Finset (Place N)) (w : ℝ) (W : Field N) :
    MeasurableSet (near L w W) ∧ (prior N).real (near L w W) = smallMass w ^ L.card := by
  letI := right_haar
  have h : MeasurePreserving (fun V => V * W⁻¹) (prior N) (prior N) := by
    unfold Torus.prior
    exact measurePreserving_mul_right _ _
  refine ⟨h.measurable (center_meas _ _),?_⟩
  rw [near,← center_mass,Measure.real,Measure.real,h.measure_preimage (center_meas L w).nullMeasurableSet]

theorem covers {W V : Field N} (h : V ∈ near L w W) {e : Place N} (v : e ∈ L) :
    defect (V e * (W e)⁻¹) ≤ w := by
  have a := h e (Set.mem_univ e)
  simp only [v,↓reduceIte] at a
  exact a

end Patch

#print axioms Patch.center_meas
#print axioms Patch.center_mass
#print axioms Patch.neighborhood
#print axioms Patch.covers

end YMCS.Level
