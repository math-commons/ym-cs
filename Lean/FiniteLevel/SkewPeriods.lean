import PhysicalAxes
/-!
# A skew lattice in residue coordinates
Lengths are site counts. A time crossing subtracts m units of the first
spatial coordinate. Transverse reversal commutes with that crossing.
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

def direct (d : Steps S) (D : Steps T) (p : Rigid.Order) (e : S ≃ T)
    (h : ∀ x i, D (e x) (p i) = e (d x i)) : Change d D p none where
  site := e
  advance := fun x i _ => h x i
  back := by simp [none]
  bijective := by simp [none]
  parallel := by simp [none]

end Lattice

namespace Periods
open Lattice Torus.Bridge Chart
variable {X Y T : ℕ+} {m : ℤ}

abbrev Z (n : ℕ+) := ZMod n.val
abbrev Rect (X Y : ℕ+) := Z X × Z Y
abbrev Cell (T X Y : ℕ+) := Rect X Y × Z T

def next (m : ℤ) (t : Z T) (x : Z X) : Z X :=
  if t.val + 1 = T.val then x - m else x

def step (T X Y : ℕ+) (m : ℤ) : Lattice.Steps (Cell T X Y) :=
  fun a => ![((a.1.1+1,a.1.2),a.2),((a.1.1,a.1.2+1),a.2),
    ((next m a.2 a.1.1,a.1.2),a.2+1)]

def sum (β : ℝ) (j r : ℕ) (T X Y : ℕ+) (m : ℤ) :=
  Lattice.partition (step T X Y m) β j r

lemma plane_zero (t : Z T) (x : Z X) : next 0 t x = x := by
  simp [next]

def east (T X Y : ℕ+) : Equiv.Perm (Cell T X Y) :=
  ((Equiv.refl _).prodCongr (Equiv.addRight 1)).prodCongr (Equiv.refl _)

lemma east_apply (a : Cell T X Y) : east T X Y a = step T X Y m a 1 := rfl

lemma east_commutes (a : Cell T X Y) (m : ℤ) (i : Axis) :
    step T X Y m (step T X Y m a i) 1 = step T X Y m (step T X Y m a 1) i := by
  fin_cases i <;> rfl

def straightSites (s a b : ℕ) : Cell (Chart.length s) (Chart.length a) (Chart.length b) ≃
    Site (dim s a b) where
  toFun u := Plane.join (N:=dim s a b) u.1 u.2
  invFun u := ((u 0,u 1),u 2)
  left_inv _ := rfl
  right_inv u := by funext i; fin_cases i <;> rfl

lemma straight_steps (s a b : ℕ) (x : Cell (Chart.length s) (Chart.length a) (Chart.length b))
    (i : Axis) :
    Torus.step (straightSites s a b x) (straight i) =
    straightSites s a b (step _ _ _ 0 x i) := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [Torus.step,straightSites,Plane.join,straight,step,plane_zero] <;> rfl

theorem ordinary (β : ℝ) (j r s a b : ℕ) :
    (sum β j r (Chart.length s) (Chart.length a) (Chart.length b) 0).re =
      signedSum β r j (dim s a b) := by
  have g := direct _ _ _ (straightSites s a b) (straight_steps s a b)
  rw [sum,g.preserves proper_straight,Lattice.ordinary]

end Periods

#print axioms Periods.plane_zero
#print axioms Periods.east_apply
#print axioms Periods.east_commutes
#print axioms Periods.straight_steps
#print axioms Periods.ordinary

end FiveBox
end YMCS.Marked.FiniteLevel
