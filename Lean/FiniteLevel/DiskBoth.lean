import DiskVolume
/-!
# Two crossed heat lists from the same volume subtraction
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

lemma first_cross (a : Trace F) (e : OneSquare.seed F (r+1) < 1) :
    Cross (fun t x => paid F r t x (1/2)) := by
  have q := paid_trace a r
  have h : (0:ℝ) < 1/2 := by norm_num
  constructor
  · exact fun _ i => q.lists (h.trans_le i) h
  · intro t i
    have b := h.trans_le i
    obtain ⟨X,w⟩ := q.lists h b
    refine ⟨X,w.1,w.2.1,fun x j => ?_⟩
    simpa only [q.turn j h b] using w.2.2 x j
  intro t i x j
  have b := h.trans_le i
  have d : 0 < x := by linarith
  rw [← q.turn d h b]
  exact paid_cap a e j le_rfl i

lemma second_cross (a : Trace F) (e : OneSquare.seed F (r+1) < 1)
    (j : 1 ≤ x) : Cross (fun t y => paid F r t x y) := by
  have q := paid_trace a r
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
  exact paid_cap a e v i (by linarith)

def radius (r : ℕ) := 8*degree r
lemma radius_big (r : ℕ) : 1 < radius r := by unfold radius; linarith [degree_one r]
lemma fits {x : ℝ} (p : x ∈ Set.Icc 1 (2*degree r)) : 4*x ≤ radius r := by
  unfold radius
  linarith [p.2]

#print axioms first_cross
#print axioms second_cross
#print axioms radius_big
#print axioms fits

end YMCS.Marked.FiniteLevel.ThinDisk
