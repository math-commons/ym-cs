import WilsonCooling
/-!
# From the translated estimates to the continuum-first plane
This module isolates two open finite-cutoff implications. Ordinary powers,
cooling, cofinality of the geometric family and the terminal readout are proved.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

namespace Schedule
variable {B : Schedule} {l j r : ℕ}

/-- At an individual mesh the initial test and extrapolation must refer to
the same choices of odd states. They may vary with the mesh. -/
def Propagates (B : Schedule) (l j r : ℕ) : Prop :=
  ∃ U : Modes, Initial r (B.rate l j r U) ∧ OneSide r (B.rate l j r U)

theorem terminal (h : B.Propagates l j r) (D : ℕ) :
    Readout l r (B.square j (ticks r D)) (scaled r D) := by
  obtain ⟨U,a,v⟩ := h
  have z := at_square (B.rules l j r U v) a D
  exact B.readout l j r (ticks_pos r D)
    (((le_max_left _ _).trans (le_max_left _ _)).trans z)

theorem deep (a : ∃ᶠ j in atTop, B.Propagates l j r) (D : ℕ) {δ : ℝ} (h : 0 < δ) :
    AtDepth l r B.R (timeAt r * B.R) (3/4*(3/4)) δ D := by
  have e : (2:ℝ)^D*(timeAt r*B.R) = (ticks r D:ℝ)*B.R := by
    unfold ticks
    push_cast
    ring
  unfold AtDepth
  rw [e]
  apply (B.approaches (ticks_pos r D)).frequently
  exact a.mono fun j w => ⟨scaled r,scaled_chain r D h.le,terminal w D⟩

theorem scalar_of_grid (hr : 0 < r) (a : ∃ᶠ j in atTop, B.Propagates l j r) :
    ThermalBound.Scalar l r := by
  obtain ⟨D,δ,h,v⟩ := finite_level hr (p:=3/4) (q:=3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (v l B.R _ B.pos (mul_pos (Nat.cast_pos.mpr (timeAt_pos r)) B.pos)
    (deep a D h)).1

/-- This is a proof obligation for translated Wilson traces. -/
def TranslationStep (B : Schedule) (l r : ℕ) : Prop :=
  ∀ᶠ j in atTop, Fit (B.logs l j) r → B.Propagates l j r

theorem plane_of_fit (hr : 0 < r) (u : B.TranslationStep l r)
    (a : ∃ᶠ j in atTop, Fit (B.logs l j) r) :
    ThermalBound.Scalar l r ∧ Constructed l := by
  have h := scalar_of_grid hr ((a.and_eventually u).mono fun _ v => v.2 v.1)
  exact ⟨h,construct h⟩

/-- A common sufficiently large finite level follows even from cofinal levels.
Schedules and the point where refinement becomes accurate may depend on l. -/
theorem cofinal {L : ℝ} (p : 0 ≤ L)
    (v : ∃ᶠ l : ℕ in atTop, ∃ B : Schedule, B.TranslationStep l (2*l) ∧
      ∃ᶠ j in atTop, CellBound (B.logs l j) l L) :
    ∃ᶠ l : ℕ in atTop, ThermalBound.Scalar l (2*l) ∧ Constructed l := by
  apply (v.and_eventually ((eventual_fit p).and (eventually_gt_atTop 0))).mono
  rintro l ⟨⟨B,u,w⟩,a,h⟩
  exact plane_of_fit (by positivity) u (w.mono fun _ b => a _ b)

end Schedule

#print axioms Schedule.terminal
#print axioms Schedule.deep
#print axioms Schedule.scalar_of_grid
#print axioms Schedule.plane_of_fit
#print axioms Schedule.cofinal

end FiveBox
end YMCS.Marked.FiniteLevel
