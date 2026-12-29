import WilsonIdentities
/-!
# Infinite volume from five ordinary Wilson boxes alone
The separate local activity test is required only for a positive gap
with nonstationary observable content. The numerical estimates remain open.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight

namespace Schedule
variable {B : Schedule} {l j r : ℕ} {c : Free.Span}

def Boxes (B : Schedule) (l r : ℕ) :=
  ∃ᶠ j in atTop, Fit (B.logs l j) r

theorem propagate_wilson (h : Fit (B.logs l j) r) : B.Propagates l j r :=
  (B.wilson_identities l j r).propagate h

theorem boxes_iff : B.Boxes l r ↔ B.FiveTest l r :=
  ⟨fun h => h.mono fun j v => ⟨B.wilson_identities l j r,v⟩,fun h => h.mono fun _ v => v.2⟩

theorem Boxes.scalar (h : B.Boxes l r) (p : 0 < r) : ThermalBound.Scalar l r :=
  (boxes_iff.mp h).scalar p

theorem Boxes.plane (h : B.Boxes l r) (p : 0 < r) : Constructed l :=
  (boxes_iff.mp h).plane p

theorem Boxes.gap (h : B.Boxes l r) (p : 0 < r) (v : Ratio01 l c) :
    GapAt l r := (boxes_iff.mp h).gap p v

theorem Boxes.short (h : B.Boxes l r) (p : 0 < r) (v : Short01 l c) :
    GapAt l r := h.gap p (short_ratio v)

theorem via_comparison
    (h : ∃ᶠ j in atTop, ∃ G : Logs, Compared (B.logs l j) G r ∧ Terminal G r) :
    B.Boxes l r := by
  apply h.mono
  rintro j ⟨_,a,b⟩
  exact fit_compared a b

theorem one_level (p : 0 < l) (h : B.Boxes l (2*l)) (v : Short01 l c) :
    GapAt l (2*l) := h.short (by positivity) v

end Schedule

#print axioms Schedule.propagate_wilson
#print axioms Schedule.boxes_iff
#print axioms Schedule.Boxes.scalar
#print axioms Schedule.Boxes.plane
#print axioms Schedule.Boxes.gap
#print axioms Schedule.Boxes.short
#print axioms Schedule.via_comparison
#print axioms Schedule.one_level

end FiveBox
end YMCS.Marked.FiniteLevel
