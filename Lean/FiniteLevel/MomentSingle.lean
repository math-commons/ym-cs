import MomentMatrix
/-!
# One prescribed Wilson trace, its square and the two partition functions
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
open ThinDisk
variable {n m j l r : ℕ}

variable (C : ∀ m j, Spatial (spatial n m j))

def singlePass (l r : ℕ) {n : ℕ} (D : ∀ m j, Spatial (spatial n m j)) :=
  ∃ m, ∃ᶠ j in atTop, ¬ compatible l r n m j (D m j)

theorem singlePass.pinned {D : ∀ m j, Spatial (spatial n m j)}
    (q : singlePass l r (n:=n) D) : pinned l r n := by
  obtain ⟨m,g⟩ := q
  exact ⟨m,g.mono fun j v => of_not_not fun h => v (of_failure _ h)⟩

theorem single_iff (o : 0 < r) (h : index r ≤ n) :
    singlePass l r (n:=n) C ↔ ThermalBound.Scalar l r := by
  refine ⟨fun q => (selected_wall o h).mp q.pinned,fun v => ?_⟩
  obtain ⟨m,u⟩ := (late_bound v (show (r:ℝ) < r+1/4 by linarith) (n:=n)
    (thin ((index_pos r).trans_le h))).exists
  exact ⟨m,((u.and (part_positive _ (grid_even m) l n 2)).mono
    fun j w => incompatible (C m j) w.1 w.2).frequently⟩

open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight InfiniteBox

theorem singlePass.plane {D : ∀ m j, Spatial (spatial (index r) m j)}
    (o : 0 < r) (q : singlePass l r (n:=index r) D) : Constructed l :=
  ThinDisk.plane o (.inr q.pinned)

theorem singlePass.level {α : Type} {U : Filter α} [U.NeBot] {δ : α → ℝ} {c : Free.Span}
    {D : ∀ m j, Spatial (spatial (index (2*l)) m j)} (o : 0 < l)
    (s : singlePass l (2*l) (n:=index (2*l)) D) (a : MixedUV.AxialTests U l c δ)
    (d : Tendsto δ U (𝓝 0)) (p : ∀ᶠ x in U, 0 < δ x) : GapAt l (2*l) :=
  a.level o (.inr s.pinned) d p

#print axioms singlePass.pinned
#print axioms single_iff
#print axioms singlePass.plane
#print axioms singlePass.level

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
