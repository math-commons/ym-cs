import MomentWinner
/-!
# A signed Wilson probe test at the explicit aspect is equivalent to thermal rank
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

def succeeds (l r n : ℕ) :=
  ∃ m : ℕ, ∃ᶠ j in atTop, ∃ (k : ℕ) (C : Fin k → Spatial (spatial n m j)),
    hit (n:=n) (m:=m) (j:=j) l r C

def universal (l r n : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ᶠ j in atTop, ∀ (k : ℕ) (C : Fin k → Spatial (spatial n m j)),
    hit (n:=n) (m:=m) (j:=j) l r C

theorem succeeds.pinned (h : succeeds l r n) : ThinDisk.pinned l r n := by
  obtain ⟨m,g⟩ := h
  refine ⟨m,g.mono fun j v => ?_⟩
  obtain ⟨k,C,q⟩ := v
  exact q.wins

theorem eventually_all (w : 0 < n) (h : ThermalBound.Scalar l r) : universal l r n := by
  filter_upwards [late_bound h (show (r:ℝ) < r+1/4 by linarith) (n:=n) (thin w)]
    with m v
  filter_upwards [v,part_positive _ (grid_even m) l n 2] with j a b
  exact fun _ C => find a b C

theorem universal.succeeds (h : universal l r n) : succeeds l r n := by
  obtain ⟨m,q⟩ := h.exists
  refine ⟨m,(q.mono fun j v => ?_).frequently⟩
  exact ⟨1,fun _ => Spatial.box 0 1 1,v _ _⟩

theorem rank_iff (o : 0 < r) (w : index r ≤ n) :
    succeeds l r n ↔ ThermalBound.Scalar l r :=
  ⟨fun q => (selected_wall o w).mp q.pinned,
   fun u => (eventually_all ((index_pos _).trans_le w) u).succeeds⟩

theorem all_iff (o : 0 < r) (w : index r ≤ n) :
    universal l r n ↔ ThermalBound.Scalar l r :=
  ⟨fun q => (rank_iff o w).mp q.succeeds,eventually_all ((index_pos _).trans_le w)⟩

#print axioms succeeds.pinned
#print axioms eventually_all
#print axioms universal.succeeds
#print axioms rank_iff
#print axioms all_iff

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
