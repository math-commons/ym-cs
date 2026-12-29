import PlateauTests
/-!
# Exact dyadic criterion for a bounded thermal rank and its dynamical consequences
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
open FiveBox FiveBox.CapSignal
variable {l : ℕ} {P : Period → ℝ} {A : Schedule}
variable {a b c : ℕ}

open InfiniteBox.FiniteRead.Fusion

def Found (l n : ℕ) :=
  ∃ r, 0 < r ∧ r ≤ n ∧ ∃ m, either (regularGrid m) l r

theorem criterion : Found l n ↔ ThermalBound.Scalar l n := by
  constructor
  · rintro ⟨r,o,u,m,h⟩
    exact h.sound (grid_even m) o u
  intro h
  obtain ⟨r,o,u,v⟩ := ranked h
  obtain ⟨m,w⟩ := v.exists
  exact ⟨r,o,u,m,.inl (w.mono fun _ g => g.1).frequently⟩

theorem plain : (∃ r, 0 < r ∧ r ≤ n ∧ ∃ m, ∃ᶠ j in atTop,
    Compare (whole (regularGrid m) l j) r) ↔ ThermalBound.Scalar l n := by
  constructor
  · rintro ⟨r,o,u,m,h⟩
    exact criterion.mp ⟨r,o,u,m,.inl h⟩
  intro h
  obtain ⟨r,o,u,v⟩ := ranked h
  obtain ⟨m,w⟩ := v.exists
  exact ⟨r,o,u,m,(w.mono fun _ g => g.1).frequently⟩

theorem capped : (∃ r, 0 < r ∧ r ≤ n ∧ ∃ m, ∃ᶠ j in atTop,
    Compare (cut (regularGrid m) l j) r) ↔ ThermalBound.Scalar l n := by
  constructor
  · rintro ⟨r,o,u,m,h⟩
    exact criterion.mp ⟨r,o,u,m,.inr h⟩
  intro h
  obtain ⟨r,o,u,v⟩ := ranked h
  obtain ⟨m,w⟩ := v.exists
  exact ⟨r,o,u,m,(w.mono fun _ g => g.2).frequently⟩

theorem failure (h : ¬ ThermalBound.Scalar l n) (o : 0 < r) (u : r ≤ n) (v : Even A.H) :
    ∀ᶠ j in atTop, ¬ Compare (whole A l j) r ∧ ¬ Compare (cut A l j) r := by
  apply Eventually.and
  · exact not_frequently.mp fun g => h (either.sound (.inl g) v o u)
  exact not_frequently.mp fun g => h (either.sound (.inr g) v o u)

theorem Found.plane (h : Found l n) : Constructed l := construct (criterion.mp h)

theorem Found.gap {c : Free.Span} (h : Found l n) (s : LocalPair.signal l c m) :
    GapAt l n := s.gap (criterion.mp h)

#print axioms criterion
#print axioms plain
#print axioms capped
#print axioms failure
#print axioms Found.plane
#print axioms Found.gap
end YMCS.Marked.FiniteLevel.Plateau
