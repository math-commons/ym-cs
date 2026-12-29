import LoopTimeMixedResult
/-!
# Shifting each positive clover test back a fixed distance, exactly on every mesh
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Local

open InfiniteBox (Upper move_add move_zero advance)
variable (x : Local) (s : ℝ≥0)

lemma room : ∃ d : ℝ≥0, 0 < d ∧ ∀ j, (d:ℝ) < x.source.data.pos j 2 := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, t < x.source.data.pos j 2 :=
    eventually_all.mpr fun j => (eventually_lt_nhds (x.source.upper.2 j)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,p,v⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨⟨t,le_of_lt v⟩,v,p⟩

variable (p : ∀ j, (s:ℝ) < x.source.data.pos j 2)

def earlier : Local where
  source := ⟨x.source.count,InfiniteBox.move x.source.data (-(s:ℝ)),
    fun _ _ e => x.source.upper.1 (funext fun i => add_right_cancel (congrFun e i)),
    fun j => by simpa only [InfiniteBox.move,InfiniteBox.shift,InfiniteBox.clock,if_true,
      ← sub_eq_add_neg] using sub_pos.mpr (p j)⟩
  sites w j i := x.sites w j i - if i = 2 then ticks s w else 0
  tracks := by
    intro j i
    by_cases h : i = 2
    · have d := (x.tracks j i).sub (InfiniteBox.round_limit (s:ℝ))
      simpa only [h,InfiniteBox.move,InfiniteBox.shift,InfiniteBox.clock,
        if_true,ticks,Int.cast_sub,mul_sub,← sub_eq_add_neg] using d
    simpa only [h,InfiniteBox.move,InfiniteBox.shift,InfiniteBox.clock,
      if_false,sub_zero,add_zero] using x.tracks j i

lemma same {n : ℕ} {P Q : Plan n} {a : Upper P} {b : Upper Q} {X : Coordinates n}
    {v : InfiniteBox.Tracks P X} {w : InfiniteBox.Tracks Q X} (e : P = Q) :
    Local.mk ⟨n,P,a⟩ X v = Local.mk ⟨n,Q,b⟩ X w := by
  subst Q
  rfl

lemma back : (x.earlier s p).later s = x := by
  unfold earlier later advance
  have e : InfiniteBox.move (InfiniteBox.move x.source.data (-(s:ℝ))) s = x.source.data := by
    rw [move_add,neg_add_cancel,InfiniteBox.move_zero]
  simp only [sub_add_cancel]
  exact same e

theorem predecessor :
    ∃ (y : Local) (d : ℝ≥0), 0 < d ∧ y.later d = x := by
  obtain ⟨d,q,v⟩ := x.room
  exact ⟨_,d,q,x.back d v⟩

end Local

end Mixed

#print axioms Mixed.Local.room
#print axioms Mixed.Local.earlier
#print axioms Mixed.Local.same
#print axioms Mixed.Local.back
#print axioms Mixed.Local.predecessor

end YMCS.Torus.WilsonLoop.Time
