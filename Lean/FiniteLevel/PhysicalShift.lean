import ResidueDrift
/-!
# Sector positivity for the actual translated Wilson polynomials
All positive mesh counts of at least two are allowed. One choice of
sector weights works for every translation and every time multiple.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Periods
open Lattice Torus.Bridge Chart
variable {X Y T : ℕ+} {m : ℤ}

variable {q L n : ℕ} {β : ℝ}

def index (X Y : ℕ+) (e : T.val = n+1) :
    Winding.Points (Rect X Y) n ≃ Cell T X Y := (Equiv.refl _).prodCongr (clock e)

theorem swap_index (a : 0 < q) (b : X.val = q*L) (e : T.val = n+1)
    (m : ℤ) (z : Winding.Points (Rect X Y) n) (i : Axis) :
    step T X Y (m*L) (index X Y e z) (straight i) =
      index X Y e (Winding.grid (drift X Y a b) m n z i) := by
  obtain ⟨⟨x,y⟩,t⟩ := z
  cases i using Fin.lastCases
  · rw [show Fin.last 2 = (2:Axis) from rfl,Winding.time,closure a b e]
    change ((next (m*L) (clock e t) x,y),clock e t + 1) =
      ((next (m*L) (clock e t) x,y),clock e (finRotate _ t))
    rw [clock_next]
  rw [Winding.space]
  rename_i k
  fin_cases k <;> rfl

lemma transfer_value (a : 0 < q) (b : X.val = q*L) (s : ℕ) (v : 0 < s)
    (β : ℝ) (j r : ℕ) (m : ℤ) :
    sum β j r (Chart.length s) X Y (m*L) = Board.value (drift X Y a b) m β j r s := by
  have e : (Chart.length s).val = s-1+1 := by rw [ShortTrace.length_val v]; omega
  have g := direct _ _ _ (index X Y e) (swap_index a b e m)
  rw [Winding.value,g.preserves proper_straight]
  rfl

def shifted (β : ℝ) (j r L : ℕ) : Momentum.Shifts :=
  fun t x y m => sum β j r (Chart.length (t*L)) (Chart.length (x*L))
    (Chart.length (y*L)) (m*L)

theorem sectors (b : 0 ≤ β) (j r : ℕ) (p : 2 ≤ L) :
    ∃ A, Momentum.Realizes (shifted β j r L) A := by
  have a : 0 < L := by omega
  apply Momentum.transfer_sectors p
  intro x y u _ _
  have k := ShortTrace.length_val (Nat.mul_pos u a)
  exact Board.has_transfer (drift _ (Chart.length (y*L)) u k) b a (j:=j) (r:=r)
    (fun t h m => transfer_value u k _ (Nat.mul_pos h a) β j r m)

lemma zero (β : ℝ) (j r L t x y : ℕ) :
    (shifted β j r L t x y 0).re = signedSum β r j (dim (t*L) (x*L) (y*L)) := by
  rw [shifted,zero_mul,ordinary]

end Periods

#print axioms Periods.swap_index
#print axioms Periods.transfer_value
#print axioms Periods.sectors
#print axioms Periods.zero

end FiveBox
end YMCS.Marked.FiniteLevel
