import PlateauReading
/-!
# From recurring lattice inequalities to a rank bound and back with slack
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

def Verdict (L : Logs) (r : ℕ) :=
  reading L r 1 1 1 ≤ r + allowanceAt r ∧
  reading L r 1 1 3 ≤ r + allowanceAt r ∧
  reading L r 1 3 3 ≤ r + allowanceAt r ∧
  reading L r 3 3 3 ≤ r + allowanceAt r

def Strict (F : Box) (r : ℕ) :=
  exp (normalize F r 1 1 1) < r + allowanceAt r ∧
  exp (normalize F r 1 1 3) < r + allowanceAt r ∧
  exp (normalize F r 1 3 3) < r + allowanceAt r ∧
  exp (normalize F r 3 3 3) < r + allowanceAt r

variable {L : ℕ → Logs}

theorem Reads.pass (w : Reads L F r) (h : ∃ᶠ j in atTop, Verdict (L j) r) : Pass F r := by
  have i := w 1 1 1 (by decide) (by decide) (by decide)
  have j := w 1 1 3 (by decide) (by decide) (by decide)
  have k := w 1 3 3 (by decide) (by decide) (by decide)
  have q := w 3 3 3 (by decide) (by decide) (by decide)
  push_cast at i j k q
  exact ⟨le_of_tendsto_of_frequently i (h.mono fun _ v => v.1),
    le_of_tendsto_of_frequently j (h.mono fun _ v => v.2.1),
    le_of_tendsto_of_frequently k (h.mono fun _ v => v.2.2.1),
    le_of_tendsto_of_frequently q (h.mono fun _ v => v.2.2.2)⟩

theorem Reads.late (w : Reads L F r) (h : Strict F r) : ∀ᶠ j in atTop, Verdict (L j) r := by
  have i := w 1 1 1 (by decide) (by decide) (by decide)
  have j := w 1 1 3 (by decide) (by decide) (by decide)
  have k := w 1 3 3 (by decide) (by decide) (by decide)
  have q := w 3 3 3 (by decide) (by decide) (by decide)
  push_cast at i j k q
  filter_upwards [i.eventually_lt_const h.1,j.eventually_lt_const h.2.1,
    k.eventually_lt_const h.2.2.1,q.eventually_lt_const h.2.2.2] with _ a b c d
  exact ⟨a.le,b.le,c.le,d.le⟩

#print axioms Reads.pass
#print axioms Reads.late
end YMCS.Marked.FiniteLevel.Plateau
