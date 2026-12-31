import ParityFirstClover
/-!
# Microscopic connected increments are small on the signed slice

At this first step there is no incoming connected mark. The statement
therefore requires no propagation assumption, even for the response
and its eighth-order tail.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open PairStep.Inherited YMCS.Curvature YMCS.Curvature.Scales
variable (S : LadderScheme l τ 1)

abbrev FirstRows (s : PairStep 1) := Resolution (Bare.emptyCarry s 1 zero_lt_one)

theorem rows (s : PairStep 1) : Nonempty (FirstRows s) := by
  obtain ⟨_,a,_⟩ := s.expansion
  obtain ⟨_,t,_⟩ := (Bare.emptyCarry s 1 zero_lt_one).expansion a
  obtain ⟨v,_,_⟩ := t.resolve
  exact ⟨v⟩

def initialPrice (z x : ℝ) (r : ℕ) :=
  (Bare.initialConstant S.setup)^2 * powerPrice S.setup.ε (2*(2+r)) * z^r *
    (x^(6-r) * Real.exp (-(decay S*x)))

variable {Z : Cluster.Sample} {s : PairStep 1} {x z : ℝ}
    (h : started S Z x s) (spacing : x = z * s.output)

include h spacing
theorem start_price (v : FirstRows s) (r : ℕ) (hr : r ≤ 6) :
    ‖s.value - v.pairPrefix (2*(2+r))‖ ≤ initialPrice S z x r := by
  obtain ⟨_,_,_,width,d,f,_⟩ := h
  refine (v.pair_price _).trans (payment s.pos s.scale spacing S.setup.room.scale width.ge
    2 r (6-r) s.wp'.le ?_ d.ge)
  rw [PairStep.weight,f 0,f 1,Nat.sub_add_cancel hr]
  exact le_of_eq (by ring)

theorem start_three (v : FirstRows s) :
    ‖s.value‖ ≤ initialPrice S z x 0 ∧
    ‖s.value - v.directBase‖ ≤ initialPrice S z x 1 ∧
    ‖s.value - (v.directBase + v.directResponse)‖ ≤ initialPrice S z x 2 := by
  have a := v.prefixes.1
  have b : v.pairPrefix 6 = v.directBase := a.2.1.trans v.new_pair.1
  have c : v.pairPrefix 8 = v.directBase + v.directResponse :=
    a.2.2.1.trans (congrArg₂ (· + ·) v.new_pair.1 v.new_pair.2)
  rw [← c,← b]
  refine ⟨?_,start_price S h spacing v 1 (by decide),?_⟩
  · simpa only [Nat.reduceMul,Nat.reduceAdd,a.1,sub_zero] using
      start_price S h spacing v 0 (by decide)
  exact start_price S h spacing v 2 (by decide)

#print axioms start_three
end YMCS.Torus.ParityClover.Grid
end
