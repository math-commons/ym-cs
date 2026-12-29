import FacetData
/-!
# Exact factorization of arbitrary overlapping four-link probes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

lemma split_complex (c : Cut N) (p : Bool) (f : Place N → ℂ) :
    ∏ e, f e = (∏ e, if c.zone true p e then f e else 1) * ((∏ e, if c.inner p e then f e else 1) * (∏ e, if c.inner p e then f (c.reflectMark p e) else 1)) := by
  let r : Equiv.Perm (Place N) := ⟨_,_,c.reflectMark_twice p,c.reflectMark_twice p⟩
  conv_rhs =>
    rhs; rhs
    rw [← Equiv.prod_comp r]
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  dsimp only [r,Equiv.coe_fn_mk]
  simp only [Cut.outer,Cut.reflectMark_twice]
  simp only [Cut.inner,Cut.together]
  by_cases a : c.zone false p e <;> by_cases b : c.zone false p (c.reflectMark p e) <;> simp [a,b]


namespace Tests
variable (F : Tests N) (c : Cut N) (s : Pattern N)

def rim (B : Field N) := ∏ e, if c.zone true true e then F.use s B e else 1
def part (B U : Field N) := ∏ e, if c.inner true e then F.use s (c.paste B U U) e else 1

lemma rim_norm (B : Field N) : ‖F.rim c s B‖ ≤ 1 := by
  rw [rim,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) (fun e _ => ?_)
  split
  · exact F.use_norm _ _ _
  simp

lemma part_cont (B : Field N) : Continuous (F.part c s B) := by
  unfold part
  refine continuous_finsetProd _ fun e _ => ?_
  split
  · exact (F.use_cont _ _).comp (c.paste_cont continuous_const continuous_id continuous_id)
  exact continuous_const

lemma factor (B U V : Field N) :
    F.eval s (c.paste B U V) = F.rim c s B * (F.part c s B U *
      conj ((F.flip c).part c (s ∘ c.reflectMark true) B V)) := by
  rw [eval,split_complex c true]
  unfold rim part
  rw [map_prod]
  refine congrArg₂ (· * ·) (prod_congr rfl fun e _ => ?_)
    (congrArg₂ (· * ·) (prod_congr rfl fun e _ => ?_) (prod_congr rfl fun e _ => ?_))
  · split
    · exact F.wall _ _ _ _ _ ‹_›
    rfl
  · split
    · exact F.half _ _ _ _ _ ‹_›
    rfl
  · by_cases h : c.inner true e
    · simp only [h,↓reduceIte,← F.mirrored c s,c.paste_swap,(F.flip c).half c _ B V U h]
    simp [h]

#print axioms rim_norm
#print axioms part_cont
#print axioms factor
end Tests
#print axioms split_complex
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
