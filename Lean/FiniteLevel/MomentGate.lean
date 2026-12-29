import MomentChoice
/-!
# One Wilson product certificate for the plane and a conditional gap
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
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open InfiniteBox

theorem no_gain (o : 0 < r) (h : index r ≤ n) (v : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ k, ∀ C : Fin k → Spatial (spatial n m j), ∀ S,
      excess (n:=n) (m:=m) (j:=j) l r C S ≤ 0 := by
  filter_upwards [ThinDisk.barrier o h v m] with j z k C S
  by_contra! q
  apply z.2
  apply (passes_iff n m j l).mp
  refine ⟨cell C S,cell_cont C S,fun X => ⟨cell_nn _ _ _,?_⟩,sub_pos.mp q⟩
  rw [← partition C X]
  exact single_le_sum (f:=fun T => cell C T X) (fun _ _ => cell_nn _ _ _) (by simp)

theorem succeeds.plane (o : 0 < r) (h : succeeds l r (index r)) : Constructed l :=
  ThinDisk.plane o (.inr h.pinned)

theorem succeeds.gap {c : Free.Span} {a : ℕ} (o : 0 < r) (h : succeeds l r (index r))
    (v : LocalPair.signal l c a) : GapAt l r :=
  ThinDisk.gap o (.inr h.pinned) v

theorem fixed.level {α : Type} {U : Filter α} [U.NeBot] {D : α → ℝ} {c : Free.Span}
    {C : ∀ m j, Fin k → Spatial (spatial (index (2*l)) m j)} (o : 0 < l)
    (s : fixed l (2*l) (index (2*l)) C) (a : MixedUV.AxialTests U l c D)
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) : GapAt l (2*l) :=
  a.level o (.inr s.succeeds.pinned) d p

#print axioms no_gain
#print axioms succeeds.plane
#print axioms succeeds.gap
#print axioms fixed.level

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
