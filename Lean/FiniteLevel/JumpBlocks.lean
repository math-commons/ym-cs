import JumpRegroup
/-!
# Exchange an arbitrary block of spatial links with an independent Haar copy
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Jump
namespace Exchange
variable {I Y : Type} [TopologicalSpace Y] (S : Set I)

def take (p : (I → G) × (I → G)) (i : I) := if i ∈ S then p.2 i else p.1 i
def links (p : (I → G) × (I → G)) := (take S p,take S p.swap)

omit [TopologicalSpace G] in
lemma links_flip : Function.Involutive (links (G:=G) S) := by
  intro p
  ext i
  all_goals simp only [links,take,Prod.fst_swap,Prod.snd_swap]; split <;> rfl

lemma take_cont : Continuous (take (G:=G) S) := by
  apply continuous_pi
  intro i
  unfold take
  split
  · exact (continuous_apply _).comp continuous_snd
  exact (continuous_apply _).comp continuous_fst

lemma links_cont : Continuous (links (G:=G) S) :=
  (take_cont S).prodMk ((take_cont S).comp continuous_swap)

theorem links_law [Fintype I] [Group G] [CompactSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure (I → G)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    MeasurePreserving (links S) (μ.prod μ) (μ.prod μ) := by
  haveI : (μ.prod μ).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  apply Bridge.preserve (links_cont S) _ _ (links_flip S).surjective
  · ext i
    all_goals simp [links,take]
  · intro a b
    ext i
    all_goals simp only [links,take,Prod.fst_swap,Prod.snd_swap,Prod.fst_mul,Prod.snd_mul,
      Pi.mul_apply]; split <;> rfl

lemma combined_cont {P : X × X → X × X} {Q : Y × Y → Y × Y}
    (a : Continuous P) (b : Continuous Q) : Continuous (combined P Q) := by
  unfold combined back group
  fun_prop

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma combined_flip {P : X × X → X × X} {Q : Y × Y → Y × Y}
    (a : Function.Involutive P) (b : Function.Involutive Q) :
    Function.Involutive (combined P Q) := by
  intro u
  have c (v : (X × X) × Y × Y) : group (back v) = v := rfl
  unfold combined
  simp only [Function.comp_apply,c]
  change back (P (P (group u).1),Q (Q (group u).2)) = _
  rw [a,b]
  rfl

end Exchange
end Jump

#print axioms Jump.Exchange.links_flip
#print axioms Jump.Exchange.take_cont
#print axioms Jump.Exchange.links_cont
#print axioms Jump.Exchange.links_law
#print axioms Jump.Exchange.combined_cont
#print axioms Jump.Exchange.combined_flip

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
