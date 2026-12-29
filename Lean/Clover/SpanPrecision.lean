import SpanThermal
/-!
# Exact tolerance and the improvement on the original five shapes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

lemma explicit (r : ℕ) (k : 0 < m) (w : m < spanAt r) :
    allowance r m = (m:ℝ)^4 /
      (2^82 * 17500 * 1536^2 * ((r:ℝ)+1)^9) := by
  rw [allowance,price,if_neg w.not_ge,spanAt,FiveBox.tiny]
  push_cast
  field_simp
  ring

lemma long_price (w : spanAt r ≤ m) :
    allowance r m = 1/(2^26 * 17500 * ((r:ℝ)+1)) := by
  rw [allowance,price,if_pos w,FiveBox.tiny]
  field_simp

lemma short_price (r : ℕ) :
    6800*(tolerance r/1024) ≤ allowance r 1 := by
  have w : 1 < spanAt r := by unfold spanAt; nlinarith [Nat.zero_le r]
  rw [explicit r one_pos w,tolerance]
  push_cast
  field_simp
  norm_num

theorem outer_cube (F : Logs) (r : ℕ) :
    Two F r 1 2 ↔ exp (number F 3) ≤ (r:ℝ)+1/8 ∧ deficit F ≤ allowance r 1 := by
  exact ⟨fun h => ⟨h.count,h.size⟩,fun h => ⟨h.1,h.2⟩⟩

#print axioms explicit
#print axioms long_price
#print axioms short_price
#print axioms outer_cube

end YMCS.Marked.FiniteLevel.WindowTest
