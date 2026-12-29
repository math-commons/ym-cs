import CutSides
/-!
# Reflect links through a site plane and preserve their Haar law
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

def long (i : Axis) := decide (i = c.axis)

def edge (e : Place N) : Place N := (c.foot (c.long e.2) e.1,e.2)

lemma edge_edge (e : Place N) : c.edge (c.edge e) = e := by simp [edge,foot_foot]

def mirror (U : Field N) : Field N :=
  fun e => if c.long e.2 then (U (c.edge e))⁻¹ else U (c.edge e)

lemma mirror_twice (U : Field N) : c.mirror (c.mirror U) = U := by
  funext e
  have a : (c.edge e).2 = e.2 := rfl
  simp only [mirror,edge_edge,a]
  split <;> simp

lemma mirror_cont : Continuous c.mirror := by
  apply continuous_pi
  intro e
  dsimp only [mirror]
  split <;> fun_prop

lemma mirror_law : MeasurePreserving c.mirror (prior N) (prior N) := by
  have p : MeasurePreserving (fun U : Field N => U ∘ c.edge) (prior N) (prior N) := by
    unfold prior
    refine Bridge.preserve (continuous_pi fun _ => continuous_apply _) rfl (fun _ _ => rfl) ?_
    exact fun V => ⟨V ∘ c.edge,by funext e; simp [edge_edge]⟩
  have inv : MeasurePreserving Inv.inv Torus.haar Torus.haar := by
    have a : MeasurePreserving (fun v : SU × SU => v.1⁻¹) (Torus.haar.prod Torus.haar) Torus.haar :=
      measurePreserving_snd.comp (measurePreserving_mul_prod_inv Torus.haar Torus.haar)
    have b : MeasurePreserving Prod.fst (Torus.haar.prod Torus.haar) Torus.haar :=
      measurePreserving_fst
    refine ⟨measurable_inv,?_⟩
    exact (congrArg (Measure.map Inv.inv) b.map_eq.symm).trans
      ((Measure.map_map measurable_inv measurable_fst).trans a.map_eq)
  let f := fun (e : Place N) (u : SU) => if c.long e.2 then u⁻¹ else u
  have t (e) : MeasurePreserving (f e) Torus.haar Torus.haar := by
    unfold f
    split
    · exact inv
    exact MeasurePreserving.id _
  exact (measurePreserving_pi _ _ t).comp p

lemma parallel (U : Field N) (x : Site N) {i : Axis} (h : i ≠ c.axis) :
    c.mirror U (x,i) = U (c.image x,i) := by
  simp [mirror,long,edge,h,foot]

lemma normal (U : Field N) (x : Site N) :
    c.mirror U (x,c.axis) = (U (c.image (Torus.step x c.axis),c.axis))⁻¹ := by
  simp [mirror,long,edge,foot]

end Cut

end SiteCut

#print axioms SiteCut.Cut.edge_edge
#print axioms SiteCut.Cut.mirror_twice
#print axioms SiteCut.Cut.mirror_cont
#print axioms SiteCut.Cut.mirror_law
#print axioms SiteCut.Cut.parallel
#print axioms SiteCut.Cut.normal

end FiveBox
end YMCS.Marked.FiniteLevel
