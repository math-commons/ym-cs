import CornerRange
/-!
# Finite thermal rank and the growth of the largest shape correction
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

open ThinDisk.Pack (finiteRank)

theorem failure_range (h : ¬ finiteRank l) (v : Even B.H) (g : Range L C) :
    ∀ᶠ j in atTop, ¬ Compare (whole B l j) L C ∧ ¬ Compare (cut B l j) L C := by
  have k : ¬ Trial B l L C := fun w => h ⟨_,Nat.ceil_pos.mpr g.pos,w.rank v g⟩
  exact (not_frequently.mp fun w => k (.inl w)).and (not_frequently.mp fun w => k (.inr w))

variable {f : ℕ → ℝ}

theorem often_finite (u : ∀ᶠ L in atTop, Range L (f L))
    (v : ∃ᶠ L in atTop, ∃ m, Trial (regularGrid m) l L (f L)) :
    finiteRank l := by
  obtain ⟨L,⟨m,w⟩,g⟩ := (v.and_eventually u).exists
  exact ⟨_,Nat.ceil_pos.mpr g.pos,w.rank (grid_even m) g⟩

theorem late (u : Tendsto f atTop atTop) (v : finiteRank l) :
    ∀ᶠ L in atTop, ∀ᶠ m in atTop, (∃ᶠ j in atTop, Compare (whole (regularGrid m) l j) L (f L)) ∧
      (∃ᶠ j in atTop, Compare (cut (regularGrid m) l j) L (f L)) := by
  obtain ⟨r,_,v⟩ := v
  have t : 0 < threshold r := by unfold threshold; positivity
  filter_upwards [u.eventually (eventually_ge_atTop (threshold r)),eventually_gt_atTop 0] with L p e
  filter_upwards [dyadic v e] with m y
  exact ⟨lift (Plateau.whole_positive _ l) e t p (y.mono fun _ g => g.1).frequently,
    lift (Plateau.cut_positive _ (grid_even m) l) e t p (y.mono fun _ g => g.2).frequently⟩

theorem growth (u : Tendsto f atTop atTop) (g : ∀ᶠ L in atTop, Range L (f L)) :
    (∃ᶠ L in atTop, ∃ m, Trial (regularGrid m) l L (f L)) ↔ finiteRank l := by
  refine ⟨often_finite g,fun v => ?_⟩
  apply (late u v).frequently.mono
  intro L h
  obtain ⟨m,w⟩ := h.exists
  exact ⟨m,.inl w.1⟩

#print axioms failure_range
#print axioms often_finite
#print axioms late
#print axioms growth
end YMCS.Marked.FiniteLevel.Corner
