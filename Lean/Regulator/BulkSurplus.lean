import BulkRelative
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart Vacuum.Forest.Coupling
open Vacuum.Slice.Continuation.Combined.Axial (doubled halved input_ratio)
variable {a : ℝ} {m : ℕ+} {M : Shape}

def BoundedSurplus (k : ℤ) :=
  ∀ (g R : ℝ), 0 < g → 0 < R → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {a : ℝ}, 0 < a → a < δ → ∀ m : ℕ+, 2 ≤ m.val → |a*m.val-R| ≤ a/2 →
      2*log (Z (halved m) (beta g a) k).re - log (Z (doubled m) (beta g a) k).re ≤ C

lemma box_log {c C y : ℝ} (v : 0 < c) (h : c ≤ y ∧ y ≤ C) :
    |log y| ≤ |log c| + |log C| := by
  have l := log_le_log v h.1
  have r := log_le_log (v.trans_le h.1) h.2
  rw [abs_le]
  constructor <;> linarith [le_abs_self (log C),neg_le_abs (log c),abs_nonneg (log c),
    abs_nonneg (log C)]

theorem uniform_surplus (x : BoxControl k) : BoundedSurplus k := by
  intro g R q t
  have v : chartBox R ⊆ sizes := fun L j i => (half_pos t).trans_le (j.1 i)
  obtain ⟨δ,c,C,j,y,u⟩ := x t q _ isCompact_Icc v
  refine ⟨3*(|log c| + |log C|) + 1,min δ R,by positivity,by positivity,?_⟩
  intro a p b m h e
  have z {M} (s : twin m M) : |logValue (beta g a) k m M| ≤ |log c| + |log C| := by
    rw [convert_log k q p h e s]
    exact box_log y (u _ (lt_min_iff.mp b).1 (fit_sample p h e s (lt_min_iff.mp b).2.le))
  rw [surplus_eq]
  linarith only [(abs_le.mp (z (close_half m))).2,(abs_le.mp (z (close_double m))).1]

end
end YMCS.Torus.ObservationGrid
