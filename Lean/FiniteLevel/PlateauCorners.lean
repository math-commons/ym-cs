import PlateauStable
/-!
# Controlling a whole cube of shapes from its four cyclic corner values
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
def Vertex (x : ℝ) := x = 1 ∨ x = 3

lemma Vertex.mem (h : Vertex x) : x ∈ Set.Icc (1:ℝ) 3 := by
  rcases h with rfl|rfl <;> constructor <;> norm_num

lemma Vertex.pos (h : Vertex x) : 0 < x := one_pos.trans_le h.mem.1

lemma along (w : HeatList f X) (a : ∀ u, Vertex u → exp (f u) ≤ C)
    (v : t ∈ Set.Icc (1:ℝ) 3) : exp (f t) ≤ C := by
  have h := (heat_convex w).le_on_segment
    (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 3))
    (by rwa [segment_eq_Icc (by norm_num : (1:ℝ) ≤ 3)] : t ∈ segment ℝ (1:ℝ) 3)
  rw [le_max_iff] at h
  exact h.elim (fun j => (exp_le_exp.mpr j).trans (a _ (Or.inl rfl)))
    (fun j => (exp_le_exp.mpr j).trans (a _ (Or.inr rfl)))

def Corners (F : Box) (C : ℝ) :=
  exp (F 1 1 1) ≤ C ∧ exp (F 1 1 3) ≤ C ∧ exp (F 1 3 3) ≤ C ∧ exp (F 3 3 3) ≤ C

lemma Corners.all (h : Corners F C) (w : Trace F) (i : Vertex t) (j : Vertex x)
    (k : Vertex y) : exp (F t x y) ≤ C := by
  have e : 0 < (3:ℝ) := by norm_num
  rcases i with rfl|rfl <;> rcases j with rfl|rfl <;> rcases k with rfl|rfl
  · exact h.1
  · exact h.2.1
  · rw [w.turn one_pos e one_pos]
    exact h.2.1
  · exact h.2.2.1
  · rw [w.turn e one_pos one_pos,w.turn one_pos e one_pos]
    exact h.2.1
  · rw [w.turn e one_pos e,w.turn e e one_pos]
    exact h.2.2.1
  · rw [w.turn e e one_pos]
    exact h.2.2.1
  exact h.2.2.2

lemma Corners.upper (h : Corners F C) (w : Trace F)
    (i : t ∈ Set.Icc (1:ℝ) 3) (j : x ∈ Set.Icc (1:ℝ) 3) (k : y ∈ Set.Icc (1:ℝ) 3) :
    exp (F t x y) ≤ C := by
  have q := one_pos.trans_le j.1
  have p := one_pos.trans_le k.1
  refine along (f:=fun t => F t x y) (w.lists q p).choose_spec ?_ i
  intro a ha
  rw [w.turn ha.pos q p]
  refine along (f:=fun y => F y a x) (w.lists ha.pos q).choose_spec ?_ k
  intro b hb
  rw [w.turn hb.pos ha.pos q]
  exact along (f:=fun x => F x b a) (w.lists hb.pos ha.pos).choose_spec (fun c hc => h.all w hc hb ha) j

#print axioms Vertex.mem
#print axioms along
#print axioms Corners.all
#print axioms Corners.upper
end YMCS.Marked.FiniteLevel.Plateau
