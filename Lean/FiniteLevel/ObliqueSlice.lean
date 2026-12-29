import PhysicalShift
/-!
# A positive transfer along the spectator coordinate
The oblique spatial quotient stays fixed as the spectator length varies.
The first spatial step includes the winding of its last row.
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

def forward (T X : ℕ+) (m : ℤ) : Equiv.Perm (Rect T X) where
  toFun a := (a.1+1,next m a.1 a.2)
  invFun a := (a.1-1,next (-m) (a.1-1) a.2)
  left_inv := by
    rintro ⟨t,x⟩
    simp only [add_sub_cancel_right,next,Int.cast_neg]
    split <;> simp
  right_inv := by
    rintro ⟨t,x⟩
    simp only [sub_add_cancel,next,Int.cast_neg]
    split <;> simp

def plane (T X : ℕ+) (m : ℤ) : Board.Steps (Rect T X) :=
  ![forward T X m,(Equiv.refl _).prodCongr (Equiv.addRight 1)]

def fixed (T X : ℕ+) (m : ℤ) : Board.Drift (plane T X m) 1 where
  pos := one_pos
  map _ := Equiv.refl _
  zero := rfl
  add _ _ := rfl
  cycle _ := rfl
  moves _ _ _ := rfl

variable {n : ℕ}
def third (T X : ℕ+) (e : Y.val = n+1) :
    Winding.Points (Rect T X) n ≃ Cell T X Y where
  toFun z := ((z.1.2,clock e z.2),z.1.1)
  invFun z := ((z.2,z.1.1),(clock e).symm z.1.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

lemma third_step (e : Y.val = n+1) (m : ℤ)
    (z : Winding.Points (Rect T X) n) (i : Axis) :
    step T X Y m (third T X e z) (spectator i) =
      third T X e (Winding.grid (fixed T X m) 0 n z i) := by
  obtain ⟨⟨t,x⟩,y⟩ := z
  cases i using Fin.lastCases
  · have h : Board.boundary (fixed T X m) 0 y = Equiv.refl _ := by
      simp [Board.boundary,fixed]
    rw [show Fin.last 2 = (2:Axis) from rfl,Winding.time,h]
    change ((x,clock e y+1),t) = ((x,clock e (finRotate _ y)),t)
    rw [clock_next]
  rw [Winding.space]
  rename_i k
  fin_cases k <;> rfl

lemma third_value (T X : ℕ+) (s : ℕ) (v : 0 < s) (β : ℝ) (j r : ℕ) (m : ℤ) :
    sum β j r T X (Chart.length s) m = Board.value (fixed T X m) 0 β j r s := by
  have e : (Chart.length s).val = s-1+1 := by rw [ShortTrace.length_val v]; omega
  have g := direct _ _ _ (third T X e) (third_step e m)
  rw [Winding.value,g.preserves proper_spectator]
  rfl

theorem positive {L : ℕ} {β : ℝ} (b : 0 ≤ β) (p : 0 < L) (j r t x : ℕ) (m : ℤ) :
    ShortTrace.PositiveSum (fun y => (shifted β j r L t x y m).re) := by
  obtain ⟨I,g,w,h,v⟩ := Board.unshifted_positive
    (fixed (Chart.length (t*L)) (Chart.length (x*L)) (m*L)) b j r p
  refine ⟨I,g,w,h,fun y a => ?_⟩
  dsimp only [shifted]
  rw [third_value _ _ _ (Nat.mul_pos a p)]
  exact v y a

end Periods

#print axioms Periods.third_step
#print axioms Periods.third_value
#print axioms Periods.positive

end FiveBox
end YMCS.Marked.FiniteLevel
