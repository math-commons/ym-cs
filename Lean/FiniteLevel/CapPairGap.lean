import CapDichotomy
/-!
# Conditional plane and gap at one finite level from two time lengths and a clover signal
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight

namespace CapSignal
variable {l n m r : ℕ} {c : Free.Span} {C : ℝ} {P : Period → ℝ}


def twoTimes (l r : ℕ) := ∃ᶠ n in atTop, passes l n (ceiling r n)

theorem two_iff (o : 0 < r) :
    (twoTimes l r ∧ Signal l c) ↔ (ThermalBound.Scalar l r ∧ Ratio01 l c) :=
  and_congr (moving_iff o) signal_iff

theorem scalar_gap (s : ThermalBound.Scalar l r) (v : Signal l c) : GapAt l r := by
  have a := ratio_signal s (signal_iff.mp v)
  exact ⟨s,construct s,a,Mass.gap_pos s a,(Mass.threshold s a).mpr le_rfl⟩

theorem bounded.gap (h : bounded l) (v : Signal l c) : ∃ r, GapAt l r := by
  obtain ⟨r,s⟩ := bounded_iff.mp h
  exact ⟨r,scalar_gap s v⟩

theorem twoTimes.plane (h : twoTimes l r) (o : 0 < r) : Constructed l :=
  construct ((moving_iff o).mp h)

theorem twoTimes.gap (h : twoTimes l r) (o : 0 < r) (v : Signal l c) : GapAt l r :=
  scalar_gap ((moving_iff o).mp h) v

theorem two_at_level (o : 0 < l) (h : twoTimes l (2*l)) (v : Signal l c) :
    GapAt l (2*l) :=
  h.gap (by positivity) v

theorem some_level (h : ∃ (k : ℕ) (c : Free.Span), 0 < k ∧ bounded k ∧ Signal k c) :
    ∃ k r : ℕ, 0 < k ∧ GapAt k r := by
  obtain ⟨k,c,p,t,v⟩ := h
  obtain ⟨r,g⟩ := t.gap v
  exact ⟨k,r,p,g⟩

#print axioms two_iff
#print axioms scalar_gap
#print axioms bounded.gap
#print axioms twoTimes.plane
#print axioms twoTimes.gap
#print axioms two_at_level
#print axioms some_level

end CapSignal
end FiveBox
end YMCS.Marked.FiniteLevel
