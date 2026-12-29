import WindingValue
/-!
# Oriented changes of coordinates for a finite lattice
A reversed edge is attached to the image of its endpoint. Its link
is inverted. Both operations preserve the normalized Haar product.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Lattice
open Matrix MeasureTheory Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexConjugate
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
variable {d : Steps S} {D : Steps T} {p : Rigid.Order} {v : Axis → Bool}

structure Change (d : Steps S) (D : Steps T) (p : Rigid.Order) (v : Axis → Bool) where
  site : S ≃ T
  advance : ∀ x i, v i = false → D (site x) (p i) = site (d x i)
  back : ∀ x i, v i = true → D (site (d x i)) (p i) = site x
  bijective : ∀ i, v i = true → Function.Bijective (fun x => d x i)
  parallel : ∀ x i j, v i = true → d (d x j) i = d (d x i) j

namespace Change
variable (a : Change d D p v)

def foot (i : Axis) (x : S) := if v i then a.site (d x i) else a.site x

omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] in
lemma full (i : Axis) : Function.Bijective (a.foot i) := by
  unfold foot
  by_cases b : v i = true
  · simpa only [foot,b,if_true,Function.comp_def] using
      a.site.bijective.comp (a.bijective i b)
  simpa only [b,Bool.false_eq_true,if_false] using a.site.bijective

def edge : S × Axis ≃ T × Axis :=
  (Equiv.prodCongrLeft (fun i => Equiv.ofBijective (a.foot i) (a.full i))).trans
    ((Equiv.refl T).prodCongr p)

def pick (b : Bool) (g : SU) := if b then g⁻¹ else g

def field (U : Links T) : Links S :=
  fun e => pick (v e.2) (U (a.foot e.2 e.1,p e.2))

omit [DecidableEq S] [DecidableEq T] in
lemma haar : MeasurePreserving a.field (law T) (law S) := by
  have t : MeasurePreserving (fun U : Links T => U ∘ a.edge) (law T) (law S) := by
    refine preserve (continuous_pi fun e => continuous_apply _) rfl (fun _ _ => rfl) ?_
    exact fun V => ⟨V ∘ a.edge.symm,by funext i; simp⟩
  have inv : MeasurePreserving Inv.inv Torus.haar Torus.haar := by
    have h : MeasurePreserving (fun z : SU × SU => z.1⁻¹) (Torus.haar.prod Torus.haar) Torus.haar :=
      measurePreserving_snd.comp (measurePreserving_mul_prod_inv Torus.haar Torus.haar)
    have f : MeasurePreserving Prod.fst (Torus.haar.prod Torus.haar) Torus.haar :=
      measurePreserving_fst
    refine ⟨measurable_inv,?_⟩
    exact (congrArg (Measure.map Inv.inv) f.map_eq.symm).trans
      ((Measure.map_map measurable_inv measurable_fst).trans h.map_eq)
  have b (i : S × Axis) : MeasurePreserving (pick (v i.2)) Torus.haar Torus.haar := by
    cases v i.2
    · exact MeasurePreserving.id _
    exact inv
  exact (measurePreserving_pi _ _ b).comp t

omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] in
lemma forward (U : Links T) (x : S) {i : Axis} (e : v i = false) :
    a.field U (x,i) = U (a.site x,p i) := by simp [field,pick,foot,e]

omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] in
lemma reverse (U : Links T) (x : S) {i : Axis} (e : v i = true) :
    a.field U (x,i) = (U (a.site (d x i),p i))⁻¹ := by simp [field,pick,foot,e]

end Change
end Lattice

#print axioms Lattice.Change.full
#print axioms Lattice.Change.haar
#print axioms Lattice.Change.forward
#print axioms Lattice.Change.reverse

end FiveBox
end YMCS.Marked.FiniteLevel
