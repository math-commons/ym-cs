import FacetSplit
/-!
# A conjugated duplicate erases all probes on the reflecting plane
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

namespace Tests
variable (F : Tests N) (c : Cut N) (s : Pattern N)

lemma same_part (B U : Field N) :
    (F.both c).part c (c.copy true true s) B U = F.part c s B U := by
  refine prod_congr rfl fun e _ => ?_
  by_cases h : c.inner true e
  · simp only [h,↓reduceIte,use,c.copy_inner true s h,both,h.1]
  simp [h]

lemma flip_part (B U : Field N) :
    ((F.both c).flip c).part c (c.copy true true s) B U = F.part c s B U := by
  refine prod_congr rfl fun e _ => ?_
  by_cases h : c.inner true e
  · have d : ¬ c.zone false true (c.reflectMark true e) :=
      fun j => h.2 ((c.together _ _).mpr ⟨h.1,j⟩)
    simp only [h,↓reduceIte,use,c.copy_inner true s h,flip,both,d,c.reflectMark_twice,
      c.mirror_twice,starRingEnd_self_apply]
  simp [h]

lemma empty_rim (B : Field N) : (F.both c).rim c (c.copy true true s) B = 1 := by
  refine prod_eq_one fun e _ => ?_
  by_cases h : c.zone true true e
  · simp [h,use,c.copy_wall true s h]
  simp [h]

lemma duplicate (B U V : Field N) :
    (F.both c).eval (c.copy true true s) (c.paste B U V) =
      F.part c s B U * conj (F.part c s B V) := by
  rw [factor,c.copy_reflect,empty_rim,same_part,flip_part,one_mul]

#print axioms same_part
#print axioms flip_part
#print axioms empty_rim
#print axioms duplicate
end Tests
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
