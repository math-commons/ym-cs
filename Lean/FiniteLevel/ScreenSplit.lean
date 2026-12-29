import ScreenReflect
/-!
# Splitting an arbitrary list into the two interiors and both boundary planes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Cut
variable (c : Cut N)
open Layer

def interiorLayers (L : List (Layer N c.axis)) : Prop :=
  ∀ F ∈ L, ¬ c.wall false F.atSite ∧ c.inside false F.atSite

lemma reverse_inside (F : Layer N c.axis) (u : ¬ c.inside false F.atSite) :
    ¬ c.wall false (c.reversed F).atSite ∧ c.inside false (c.reversed F).atSite := by
  change ¬ c.wall false (c.foot false F.atSite) ∧ c.inside false (c.foot false F.atSite)
  refine ⟨?_,(c.side_or _ _).resolve_left u⟩
  intro h
  exact u ((c.wall_iff _ _).mp ((c.wall_reflected _ _).mp h)).1

def splitLayers (L A P Q : List (Layer N c.axis)) :=
  c.interiorLayers P ∧ c.interiorLayers Q ∧ P.length + Q.length ≤ L.length ∧
    ∀ B U V, Layer.eval L (c.paste B U V) =
      Layer.eval A B * (Layer.eval P U * conj (Layer.eval Q V))

lemma split_list (L : List (Layer N c.axis)) : ∃ A P Q, c.splitLayers L A P Q := by
  induction L with
  | nil =>
    refine ⟨[],[],[],?_⟩
    simp [splitLayers,interiorLayers]
  | cons F L ih =>
    obtain ⟨A,P,Q,p,q,h,v⟩ := ih
    by_cases b : c.wall false F.atSite
    · refine ⟨F::A,P,Q,p,q,by simp only [List.length_cons]; omega,?_⟩
      intro B U V
      simp only [Layer.cons,c.onWall F B U V b,v]
      ring
    by_cases a : c.inside false F.atSite
    · refine ⟨A,F::P,Q,?_,q,by simp only [List.length_cons]; omega,?_⟩
      · intro G g
        rcases List.mem_cons.mp g with rfl|d
        · exact ⟨b,a⟩
        exact p G d
      intro B U V
      simp only [Layer.cons,c.onLeft F B U V b a,v]
      ring
    · refine ⟨A,P,c.reversed F::Q,p,?_,by simp only [List.length_cons]; omega,?_⟩
      · intro G g
        rcases List.mem_cons.mp g with rfl|d
        · exact c.reverse_inside F a
        exact q G d
      intro B U V
      simp only [Layer.cons,c.onRight F B U V a,v,map_mul]
      ring

lemma split_strict (F : Layer N c.axis) (L : List (Layer N c.axis)) (b : c.wall false F.atSite) :
    ∃ A P Q, c.splitLayers (F::L) A P Q ∧ P.length + Q.length ≤ L.length := by
  obtain ⟨A,P,Q,p,q,h,v⟩ := c.split_list L
  refine ⟨F::A,P,Q,⟨p,q,by simp only [List.length_cons]; omega,?_⟩,h⟩
  intro B U V
  simp only [Layer.cons,c.onWall F B U V b,v]
  ring

#print axioms reverse_inside
#print axioms split_list
#print axioms split_strict
end Cut

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
