import MomentRank
/-!
# A predetermined list of loops with a fixed choice of signs through refinement
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
variable {n m j l r k : ℕ}


open ThinDisk

def fixed (l r n : ℕ) (C : ∀ m j, Fin k → Spatial (spatial n m j)) :=
  ∃ m : ℕ, ∃ S : Finset (Fin k), ∃ᶠ j in atTop,
    CapSignal.part (regularGrid m) l n 2 j <
      8 * testPrice r * (2:ℝ)^k * excess (n:=n) (m:=m) (j:=j) l r (C m j) S

lemma pigeon {I : Type} [Fintype I] {g : I → ℕ → Prop}
    (p : ∀ᶠ j in atTop, ∃ i, g i j) : ∃ i, ∃ᶠ j in atTop, g i j := by
  by_contra h
  have u : ∀ i, ∀ᶠ j in atTop, ¬g i j := fun i => not_frequently.mp (fun f => h ⟨i,f⟩)
  obtain ⟨j,⟨i,a⟩,b⟩ := (p.and (Filter.eventually_all.mpr u)).exists
  exact b i a

variable {C : ∀ m j, Fin k → Spatial (spatial n m j)}

theorem fixed.succeeds (p : fixed l r n C) : succeeds l r n := by
  obtain ⟨m,S,h⟩ := p
  exact ⟨m,h.mono fun j v => ⟨k,C m j,S,v⟩⟩

theorem fixed_iff (o : 0 < r) (w : index r ≤ n)
    (C : ∀ m j, Fin k → Spatial (spatial n m j)) :
    fixed l r n C ↔ ThermalBound.Scalar l r := by
  refine ⟨fun a => (rank_iff o w).mp a.succeeds,fun h => ?_⟩
  obtain ⟨m,z⟩ := ((all_iff o w).mpr h).exists
  exact ⟨m,pigeon (z.mono fun j a => a k (C m j))⟩

#print axioms pigeon
#print axioms fixed.succeeds
#print axioms fixed_iff

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
