import TwinObserve
/-!
# Dilation of site reflection planes in all three periodic coordinates
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Axes
open YMCS.TreeQuotient (segment)
open Prediction YMCS.LatticePaths
variable {x : Site N} {i : Axis}

def grow (l : ℕ+) (n : ℕ+) : ZMod n.val →+ ZMod (l.val*n.val) where
  toFun z := (l.val*z.val:ℕ)
  map_zero' := by simp
  map_add' a b := by
    rw [ZMod.val_add,Cells.scale, mul_add, Nat.cast_add]

lemma grow_val {n₀ : ℕ+} (z : ZMod n₀.val) (l : ℕ+) : (grow l n₀ z).val = l.val*z.val :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) l.property)

lemma enough (c : Cut N) (l : ℕ+) : 2 ≤ l.val*c.width :=
  c.two.trans (Nat.le_mul_of_pos_left _ l.property)

def lifted (l : ℕ+) (c : Cut N) : Cut (Cells.fine l N) where
  axis := c.axis
  base := grow l (N c.axis) c.base
  n := l.val*c.width - 2
  period := by
    change l.val*(N c.axis).val = _
    rw [c.period_width,mul_add]
    have := enough c l
    unfold endIndex
    omega

lemma width (l : ℕ+) (c : Cut N) : (lifted l c).width = l.val*c.width :=
  Nat.sub_add_cancel (enough c l)

lemma distance (l : ℕ+) (c : Cut N) (x : Site N) :
    (lifted l c).height (Cells.start l x) = l.val*c.height x := by
  change (grow l (N c.axis) (x c.axis) - grow l (N c.axis) c.base).val = _
  rw [← map_sub,grow_val]
  rfl

lemma image (l : ℕ+) (c : Cut N) (x : Site N) :
    (lifted l c).image (Cells.start l x) = Cells.start l (c.image x) := by
  funext i
  by_cases e : i = c.axis
  · subst i
    change (lifted l c).image (Cells.start l x) (lifted l c).axis = grow l (N c.axis) ((c.image x) c.axis)
    rw [Cut.image_same,Cut.image_same,map_sub,map_add]
    rfl
  rw [(lifted l c).image_ne _ e]
  simp only [Cells.start,c.image_ne _ e]

#print axioms image
#print axioms distance

end Axes

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
