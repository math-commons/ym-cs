import PeriodFibers
/-!
# Proper change of time direction on the residue grid
Exchange the two lifted coordinates and reverse the spectator. The
resulting site and link bijections identify the two complex traces.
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

variable {U V : ℕ+} {k : ℤ}

def place (T X : ℕ+) (m t x : ℤ) (y : Z Y) : Cell T X Y :=
  let z := reduce T X m t x
  ((z.2,y),z.1)

lemma onto (T X Y : ℕ+) (m : ℤ) (z : Cell T X Y) :
    ∃ (t x : ℤ) (y : Z Y), z = place T X m t x y := by
  obtain ⟨⟨x,y⟩,t⟩ := z
  refine ⟨t.val,x.val,y,?_⟩
  have e := reduced_all T X m (t,x)
  change reduce T X m t.val x.val = _ at e
  simp only [place,e]

lemma place_zero (T X : ℕ+) (m t x : ℤ) (y : Z Y) :
    step T X Y m (place T X m t x y) 0 = place T X m t (x+1) y := by
  unfold place
  rw [reduced_right]
  rfl

lemma place_two (T X : ℕ+) (m t x : ℤ) (y : Z Y) :
    step T X Y m (place T X m t x y) 2 = place T X m (t+1) x y := by
  unfold place
  rw [reduced_up]
  rfl

namespace Dual
variable (h : Dual T X m U V k)

def cells (h : Dual T X m U V k) (Y : ℕ+) : Cell T X Y ≃ Cell U V Y where
  toFun z := let a := h.bijection (z.2,z.1.1); ((a.2,-z.1.2),a.1)
  invFun z := let a := h.bijection.symm (z.2,z.1.1); ((a.2,-z.1.2),a.1)
  left_inv z := by simp
  right_inv z := by simp

lemma action (h : Dual T X m U V k) (t x : ℤ) (y : Z Y) :
    h.cells Y (place T X m t x y) = place U V k x t (-y) := by
  simp only [cells,Equiv.coe_fn_mk,place,Prod.mk.eta,h.bijection_reduce]

def iso (h : Dual T X m U V k) (Y : ℕ+) :
    Change (step T X Y m) (step U V Y k) exchange Lattice.reflected where
  site := h.cells Y
  advance := by
    intro a i p
    obtain ⟨t,x,y,rfl⟩ := onto T X Y m a
    fin_cases i
    · change step U V Y k _ 2 = h.cells Y (step T X Y m _ 0)
      rw [h.action,place_zero,place_two,h.action]
    · exact (by decide : Lattice.reflected 1 ≠ false) p |>.elim
    change step U V Y k _ 0 = h.cells Y (step T X Y m _ 2)
    rw [h.action,place_two,place_zero,h.action]
  back := by
    intro a i p
    have e : i = 1 := by simpa [Lattice.reflected] using p
    subst i
    rw [show Lattice.exchange 1 = 1 by decide]
    simp [step,cells]
  bijective := by
    intro i p
    have e : i = 1 := by simpa [Lattice.reflected] using p
    subst i
    exact (east T X Y).bijective
  parallel := by
    intro x i j p
    have e : i = 1 := by simpa [Lattice.reflected] using p
    subst i
    exact east_commutes x m j

include h in
theorem read (β : ℝ) (j r : ℕ) (Y : ℕ+) :
    sum β j r T X Y m = sum β j r U V Y k :=
  (h.iso Y).preserves proper_exchange β j r

end Dual
end Periods

#print axioms Periods.onto
#print axioms Periods.place_zero
#print axioms Periods.place_two
#print axioms Periods.Dual.action
#print axioms Periods.Dual.read

end FiveBox
end YMCS.Marked.FiniteLevel
