import TreeFrames
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical
namespace Slice
open Cells Schur.Estimate LatticePaths

theorem right_haar : haar.IsMulRightInvariant := by
  constructor
  intro g
  have h : Measurable (fun x : SU => x * g) := measurable_id.mul_const _
  letI := Measure.isProbabilityMeasure_map (μ := haar) h.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

def law (I : Type) [Fintype I] : Measure (I → SU) := Measure.pi fun _ => haar
instance prob_law (I : Type) [Fintype I] : IsProbabilityMeasure (law I) := by
  unfold law
  infer_instance

lemma fixed_frame {I : Type} [Fintype I] (a b : I → SU) :
    MeasurePreserving (fun z => a * z * b) (law I) (law I) := by
  letI := right_haar
  unfold law
  exact (measurePreserving_mul_right _ b).comp (measurePreserving_mul_left _ a)

/-- The frame may depend arbitrarily and measurably on all the fixed
edges. Normalize Haar just once on the eliminated variables. -/
theorem release {I J : Type} [Fintype I] [Fintype J]
    (g : (I → SU) × (J → SU) → (J → SU)) (hg : Measurable g)
    (h : ∀ t, ∃ a b : J → SU, ∀ z, g (t,z) = a * z * b) :
    MeasurePreserving g ((law I).prod (law J)) (law J) := by
  refine ⟨hg,?_⟩
  ext s hs
  rw [Measure.map_apply hg hs,Measure.prod_apply (hg hs)]
  have e (t : I → SU) :
      law J (Prod.mk t ⁻¹' (g ⁻¹' s)) = law J s := by
    obtain ⟨a,b,he⟩ := h t
    rw [← Set.preimage_comp,show g ∘ Prod.mk t = (fun z => a * z * b) from funext he]
    exact (fixed_frame a b).measure_preimage hs.nullMeasurableSet
  simp only [e,lintegral_const,measure_univ,mul_one]

abbrev Held (l : ℕ+) (M : Shape) := Fixed l M → SU
abbrev Moving (l : ℕ+) (M : Shape) := Free l M → SU

def separate (l : ℕ+) (M : Shape) : Field (fine l M) ≃ᵐ Held l M × Moving l M :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => SU) (marked l M)

lemma split_measure (l : ℕ+) (M : Shape) :
    MeasurePreserving (separate l M) (prior (fine l M))
      ((law (Fixed l M)).prod (law (Free l M))) :=
  measurePreserving_piEquivPiSubtypeProd (fun _ => haar) (marked l M)

def restore (l : ℕ+) (M : Shape) (z : Moving l M) := (separate l M).symm (1,z)

lemma fixed_value (t : Held l M) (z : Moving l M) (e : Fixed l M) :
    (separate l M).symm (t,z) e = t e := by
  have a := (separate l M).apply_symm_apply (t,z)
  exact congrFun (congrArg Prod.fst a) e

lemma free_value (t : Held l M) (z : Moving l M) (e : Free l M) :
    (separate l M).symm (t,z) e = z e := by
  have a := (separate l M).apply_symm_apply (t,z)
  exact congrFun (congrArg Prod.snd a) e

lemma on_restore (z : Moving l M) : OnTree l M (restore l M z) :=
  tree_iff.mpr fun e => fixed_value _ _ e

end Slice

end
end YMCS.Torus.Vacuum
