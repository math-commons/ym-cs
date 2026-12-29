import CornerNecessary
/-!
# A four-box criterion equivalent to a thermal rank bound at cubic aspect
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}
variable {P : Period → ℝ} {G : ℕ → Logs}
open Plateau (whole cut)

open InfiniteBox.FiniteRead.Fusion

def Found (l r L : ℕ) := ∃ m, Win (regularGrid m) l r L

theorem criterion (o : 0 < r) (p : aspect r ≤ L) : Found l r L ↔ ThermalBound.Scalar l r := by
  constructor
  · rintro ⟨m,w⟩
    exact w.scalar o p (grid_even m)
  intro g
  obtain ⟨m,w⟩ := (dyadic g ((aspect_pos r).trans_le p)).exists
  exact ⟨m,.inl (w.mono fun _ z => z.1).frequently⟩

theorem plain (o : 0 < r) (p : aspect r ≤ L) :
    (∃ m, ∃ᶠ j in atTop, Compare (whole (regularGrid m) l j) L (threshold r)) ↔
      ThermalBound.Scalar l r := by
  constructor
  · rintro ⟨m,w⟩
    exact (criterion o p).mp ⟨m,.inl w⟩
  intro g
  obtain ⟨m,w⟩ := (dyadic g ((aspect_pos r).trans_le p)).exists
  exact ⟨m,(w.mono fun _ z => z.1).frequently⟩

theorem capped (o : 0 < r) (p : aspect r ≤ L) :
    (∃ m, ∃ᶠ j in atTop, Compare (cut (regularGrid m) l j) L (threshold r)) ↔
      ThermalBound.Scalar l r := by
  constructor
  · rintro ⟨m,w⟩
    exact (criterion o p).mp ⟨m,.inr w⟩
  intro g
  obtain ⟨m,w⟩ := (dyadic g ((aspect_pos r).trans_le p)).exists
  exact ⟨m,(w.mono fun _ z => z.2).frequently⟩

theorem failure (o : 0 < r) (p : aspect r ≤ L) (g : ¬ ThermalBound.Scalar l r)
    (e : Even B.H) :
    ∀ᶠ j in atTop, ¬ Compare (whole B l j) L (threshold r) ∧
      ¬ Compare (cut B l j) L (threshold r) := by
  apply Eventually.and
  · exact not_frequently.mp fun w => g (Win.scalar (.inl w) o p e)
  exact not_frequently.mp fun w => g (Win.scalar (.inr w) o p e)

theorem Found.plane (w : Found l r L) (o : 0 < r) (p : aspect r ≤ L) : Constructed l :=
  construct ((criterion o p).mp w)

theorem Found.gap {c : Free.Span} (w : Found l r L) (o : 0 < r) (p : aspect r ≤ L)
    (v : LocalPair.signal l c m) : GapAt l r :=
  v.gap ((criterion o p).mp w)

#print axioms criterion
#print axioms plain
#print axioms capped
#print axioms failure
#print axioms Found.plane
#print axioms Found.gap
end YMCS.Marked.FiniteLevel.Corner
