import LoopTimeChargeOnly
/-!
# Isolation of an insertion from arbitrary strictly delayed histories
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

lemma distinct_stamp (d : G.Grows f) {s : ℝ} (v : s ≠ 0) :
    ∀ᶠ j in f, (G.round j s : Stamp (G.box j)) ≠ 0 := by
  rcases v.lt_or_gt with y|y
  · have h := (d.rounded (fun _ => s) tendsto_const_nhds).neg
    filter_upwards [d.positive h (neg_pos.mpr y),h.period_lt d] with j p q eq
    apply q.not_ge
    exact Int.le_of_dvd p ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [Int.cast_neg,eq,neg_zero]))
  exact (separated_dates d (t:=⟨s,y.le⟩) y).mono fun _ h => h.symm

lemma distinct_marks (d : G.Grows f) {w : Tape ℝ} (v : ∀ p ∈ w, p.1 ≠ 0) :
    ∀ᶠ j in f, 0 ∉ marks (G.box j) (retime (G.round j) w) := by
  induction w with
  | nil => simp [retime,marks]
  | cons p w ih =>
    filter_upwards [distinct_stamp d (v _ List.mem_cons_self),
      ih (fun _ q => v _ (List.mem_cons_of_mem _ q))] with j h g
    exact fun y => (List.mem_cons.mp y).elim h.symm g

lemma shifted_marks (x y : History) (p : 0 < t) :
    ∀ u ∈ reverse (later t x).word ++ (later t y).word, u.1 ≠ 0 := by
  intro u h
  rcases List.mem_append.mp h with a|a
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp a
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact neg_ne_zero.mpr (add_pos_of_nonneg_of_pos (x.forward _ hw) p).ne'
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp a
  exact (add_pos_of_nonneg_of_pos (y.forward _ hv) p).ne'

end Charge

#print axioms Charge.distinct_stamp
#print axioms Charge.distinct_marks
#print axioms Charge.shifted_marks

end YMCS.Torus.WilsonLoop.Time
