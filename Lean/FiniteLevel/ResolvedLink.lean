import ResolvedDiffuse
/-!
# A free occurrence of one oriented edge gives Haar holonomy
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}


open YMCS.Level.Patch
abbrev Edge (N : Shape) := Site N × Axis

def free (H : Field N → SU) (e : Edge N) :=
  ∀ U, ∃ B : SU, ∀ V, H (refresh {e} (U,V)) = V e * B

theorem haar_link {H : Field N → SU} {e : Edge N}
    (a : free H e) (b : Measurable H) :
    MeasurePreserving H (prior N) haar := by
  letI := Slice.right_haar
  have y : MeasurePreserving (fun V : Field N => V e) (prior N) haar :=
    measurePreserving_eval (fun _ => haar) e
  refine ⟨b,?_⟩
  ext S m
  rw [Measure.map_apply b m,← (invariant {e}).measure_preimage (b m).nullMeasurableSet,
    Measure.prod_apply ((measurable {e}) (b m))]
  have f (U : Field N) :
      prior N (Prod.mk U ⁻¹' (refresh {e} ⁻¹' (H ⁻¹' S))) = haar S := by
    obtain ⟨B,h⟩ := a U
    have d : (Prod.mk U ⁻¹' (refresh {e} ⁻¹' (H ⁻¹' S))) =
        (fun V : Field N => V e * B) ⁻¹' S := by
      ext V
      simp only [Set.mem_preimage,h]
    rw [d]
    exact ((measurePreserving_mul_right haar B).comp y).measure_preimage m.nullMeasurableSet
  simp_rw [f]
  simp

def Nonatomic (X : Field N → ℝ) := ∀ t : ℝ, prior N {U | X U = t} = 0

theorem no_atom {H : Field N → SU} {e : Edge N} (a : free H e) (b : Measurable H) :
    Nonatomic (fun U => scalar (H U)) := by
  intro t
  exact ((haar_link a b).measure_preimage
    (measurableSet_eq_fun scalar_cont.measurable (measurable_const (a:=t))).nullMeasurableSet).trans (atom t)

#print axioms haar_link
#print axioms no_atom

end YMCS.Resolved
