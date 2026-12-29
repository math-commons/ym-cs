import ArcCool
/-!
# Two-dimensional propagation at the same Euclidean time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Arc
open Metric

lemma Short.first (a : Short F r s) (j : 1/2 ≤ y) :
    Cross (fun t x => paid F r t x y) := by
  have q := paid_trace a.trace r
  have h : (0:ℝ) < 1/2 := by norm_num
  have k := h.trans_le j
  constructor
  · exact fun _ i => q.lists (h.trans_le i) k
  · intro t i
    have b := h.trans_le i
    obtain ⟨X,w⟩ := q.lists k b
    refine ⟨X,w.1,w.2.1,fun x u => ?_⟩
    simpa only [q.turn u k b] using w.2.2 x u
  intro t i x u
  have b := h.trans_le i
  have d : 0 < x := by linarith
  rw [← q.turn d k b]
  exact cap a.trace a.ceiling u j i

lemma Short.second (a : Short F r s) (j : 1 ≤ x) :
    Cross (fun t y => paid F r t x y) := by
  have q := paid_trace a.trace r
  have h : (0:ℝ) < 1/2 := by norm_num
  have l := zero_lt_one.trans_le j
  constructor
  · exact fun _ i => q.lists l (h.trans_le i)
  · intro t i
    have b := h.trans_le i
    obtain ⟨X,w⟩ := q.lists b l
    refine ⟨X,w.1,w.2.1,fun y u => ?_⟩
    simp only [q.turn b l u]
    exact w.2.2 y u
  intro t i y v
  have b := h.trans_le i
  have d : 0 < y := by linarith
  rw [q.turn b l d]
  exact cap a.trace a.ceiling v i (by linarith)

def bill (r : ℕ) (D : ℝ) := expense (radius r) (expense (radius r) D)

lemma bill_nn (r : ℕ) (b : 0 ≤ D) : 0 ≤ bill r D :=
  expense_nn (four _) (expense_nn (four _) b)

theorem Short.spread (a : Short F r t) (l : t ≤ span (radius r)/8)
    (b : 0 ≤ D) (k : degree r*freeze r (bill r D)*t ≤ 1/4)
    (i : x ∈ Set.Icc 1 (2*degree r)) (j : y ∈ Set.Icc 1 (2*degree r)) :
    |atSquare F r 1 x y| ≤ exp (-D) := by
  have g : (1:ℝ)/2 ≤ 1 := by norm_num
  refine read (four r) b ((a.second i.1).lift (radius_big r) g r) ?_ j.1 (fits j)
  intro y u v
  refine read (x:=x) (f:=fun z => atSquare F r 1 z y) (four r) (expense_nn (four _) b) ((a.first u).lift (radius_big r) g r) ?_ i.1 (fits i)
  intro x q z
  exact a.cool l (bill_nn _ b) k ⟨q,z⟩ ⟨u,v⟩

#print axioms Short.first
#print axioms Short.second
#print axioms bill_nn
#print axioms Short.spread
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
