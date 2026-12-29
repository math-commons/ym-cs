import LinkCopy
/-!
# Splitting labeled observables across the same cut as the determinant
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Cut
variable (c : Cut N)
def interiorC (p : Bool) (f : Place N → ℂ) :=
  ∏ e, if c.inner p e then f e else 1

def sharedC (p : Bool) (f : Place N → ℂ) :=
  ∏ e, if c.zone true p e then f e else 1

lemma split_prodC (p : Bool) (f : Place N → ℂ) :
    ∏ e, f e = c.sharedC p f * (c.interiorC p f * c.interiorC p (f ∘ c.reflectMark p)) := by
  let r : Equiv.Perm (Place N) := ⟨_,_,c.reflectMark_twice p,c.reflectMark_twice p⟩
  unfold sharedC interiorC
  conv_rhs =>
    rhs; rhs
    rw [← Equiv.prod_comp r]
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  dsimp only [r,Equiv.coe_fn_mk,Function.comp_apply]
  simp only [outer,reflectMark_twice]
  simp only [inner,together]
  by_cases a : c.zone false p e <;> by_cases b : c.zone false p (c.reflectMark p e) <;> simp [a,b]


variable (F : Sources N)

def wallFactor (l : Labels N) (B : Field N) :=
  c.sharedC false fun e => F.useAt (l e) (B e)

def openFactor (l : Labels N) (U : Field N) :=
  c.interiorC false fun e => F.useAt (l e) (U e)

lemma wall_norm (l : Labels N) (B : Field N) : ‖c.wallFactor F l B‖ ≤ 1 := by
  rw [wallFactor,sharedC,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) fun e _ => ?_
  split
  · exact F.bound_at _ _
  · simp

lemma open_cont (l : Labels N) : Continuous (c.openFactor F l) := by
  unfold openFactor interiorC
  apply continuous_finsetProd
  intro e _
  split
  · exact (F.cont_at _).comp (continuous_apply e)
  · exact continuous_const

lemma split_link (l : Labels N) (B U V : Field N) :
    (∏ e, F.useAt (l e) (c.paste B U V e)) =
      c.wallFactor F l B * (c.openFactor F l U * conj (c.openFactor F (c.flipLabels l) V)) := by
  rw [c.split_prodC false]
  unfold wallFactor openFactor sharedC interiorC
  rw [map_prod]
  refine congrArg₂ (· * ·) (prod_congr rfl fun e _ => ?_)
    (congrArg₂ (· * ·) (prod_congr rfl fun e _ => ?_) (prod_congr rfl fun e _ => ?_))
  · by_cases h : c.zone true false e
    · simp only [h,↓reduceIte,c.paste_wall B U V e h]
    simp only [h,↓reduceIte]
  · by_cases h : c.inner false e
    · have a : ¬ c.wall (c.long e.2) e.1 := h.2
      have b : c.inside (c.long e.2) e.1 := h.1
      simp only [h,↓reduceIte,paste,a,b]
    simp only [h,↓reduceIte]
  · by_cases h : c.inner false e
    · have p := (c.outer false (c.reflectMark false e)).mp (by rwa [reflectMark_twice])
      have a : ¬ c.wall (c.long (c.reflectMark false e).2) (c.reflectMark false e).1 :=
        fun b => h.2 ((c.wall_reflected _ _).mp b)
      have b : ¬ c.inside (c.long (c.reflectMark false e).2) (c.reflectMark false e).1 := p
      simp only [h,↓reduceIte,Function.comp_apply,paste,a,b,flipLabels,F.reflected,mirror]
      change F.useAt _ (if c.long e.2 then (V (c.reflectMark false (c.reflectMark false e)))⁻¹
        else V (c.reflectMark false (c.reflectMark false e))) = _
      rw [reflectMark_twice]
    simp [h]

end Cut

end SiteCut

#print axioms SiteCut.Cut.split_prodC
#print axioms SiteCut.Cut.wall_norm
#print axioms SiteCut.Cut.open_cont
#print axioms SiteCut.Cut.split_link

end FiveBox
end YMCS.Marked.FiniteLevel
