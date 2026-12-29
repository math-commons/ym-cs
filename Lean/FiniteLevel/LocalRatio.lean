import SweepPlane
import FusionFreeLimit
/-!
# Strict inequalities for one word and its eight simultaneous reflections on one fixed cube
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox
open Finset
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut

namespace LocalPair
variable {l n m r : ℕ} {c : Free.Span} {P : Plan m}
def slack (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
def target (l : ℕ) (c : Free.Span) (P : Plan m) :=
  ‖InfiniteBox.physical l P (Free.cube c)‖
def copies (l : ℕ) (c : Free.Span) (P : Plan m) :=
  ‖Free.free_octet l P c‖

def hits (l n : ℕ) (c : Free.Span) (P : Plan m) (H : ℝ) :=
  (n:ℝ) < H ∧ (1-slack n)*H < target l c P ∧ target l c P < H ∧ copies l c P < H^8

def unbounded (l : ℕ) (c : Free.Span) (m : ℕ) :=
  ∀ n : ℕ, ∃ (P : Plan m) (H : ℝ), Valid P ∧ Free.Fits P c ∧ hits l n c P H

variable {H : ℝ}

theorem hits.pos (h : hits l n c P H) : 0 < H :=
  (Nat.cast_nonneg n).trans_lt h.1

theorem hits.full (h : hits l n c P H) (v : Valid P) (q : Free.Fits P c) :
    Free.FreeFull l P c c c H :=
  ((Free.free_octet_limit l v q).norm.eventually
    (gt_mem_nhds h.2.2.2)).mono fun _ a => a.le

theorem hits.norm (h : hits l n c P H) :
    1-slack n < ‖((H⁻¹:ℝ):ℂ) * InfiniteBox.physical l P (Free.cube c)‖ ∧
      ‖((H⁻¹:ℝ):ℂ) * InfiniteBox.physical l P (Free.cube c)‖ < 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos)]
  rw [lt_inv_mul_iff₀ h.pos,inv_mul_lt_iff₀ h.pos,mul_one,mul_comm H]
  exact ⟨h.2.1,h.2.2.1⟩

#print axioms hits.pos
#print axioms hits.full
#print axioms hits.norm

end LocalPair
end FiveBox
end YMCS.Marked.FiniteLevel
