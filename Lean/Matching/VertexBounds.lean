import VertexPatch
import DiracEntryDecay
/-!
# The support and size of a single differentiated link
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson
open YMCS.Curvature.Block
open YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

lemma forward_entry (x : Point m) (i c k : Axis) (a b : Torus.State (cube m)) :
    Wilson.forward (pin x i c) k a.1 b.1 a.2.1 b.2.1 =
      if a.1 = x ∧ k = i ∧ b.1 = step x i then
        Torus.seam x i * colorPart (c,a.2.1,b.2.1) else 0 := by
  have z : Vacuum.algebra (fun _ => 0) = 0 := by ext u v; fin_cases u <;> fin_cases v <;> simp [Vacuum.algebra]
  by_cases u : a.1 = x ∧ k=i
  · obtain ⟨e,rfl⟩ := u
    have p : (fun j => pin x k c ((x,k),j)) = Pi.single c 1 := by
      funext j
      simp [pin,Pi.single_apply]
    rw [Wilson.forward,e,p]
    simp [colorPart,eq_comm]
  · have f : (fun j => pin x i c ((a.1,k),j)) = fun _ => 0 := by
      funext j
      simp [pin,u]
    have g : ¬ (a.1 = x ∧ k=i ∧ b.1 = step x i) := fun h => u ⟨h.1,h.2.1⟩
    rw [if_neg g,Wilson.forward,f,z]
    simp

lemma forward_bound (x : Point m) (i c k : Axis) (a b : Torus.State (cube m)) :
    ‖Wilson.forward (pin x i c) k a.1 b.1 a.2.1 b.2.1‖ ≤ kit colorPart := by
  rw [forward_entry]
  split
  · rw [norm_mul,show ‖Torus.seam x i‖ = 1 by unfold Torus.seam; split <;> simp,one_mul]
    exact kit_le _ _
  · rw [norm_zero]; exact (kit_pos _).le

def vertexCost := 3 * (2 * (kit spinPart * kit colorPart))
lemma vertex_pos : 0 < vertexCost :=
  mul_pos (by norm_num) (mul_pos (by norm_num) (mul_pos (kit_pos _) (kit_pos _)))

lemma vertex_bound (x : Point m) (i c : Axis) (a b : Torus.State (cube m)) :
    ‖vertex (cube m) (pin x i c) a b‖ ≤ vertexCost := by
  rw [vertex_entry,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  suffices ∀ k : Axis, ‖directed (pin x i c) k a b‖ ≤ 2 * (kit spinPart * kit colorPart) by
    refine (sum_le_sum (fun k _ => this k)).trans_eq ?_
    simp [vertexCost,Axis]
  intro k
  rw [directed,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
  · exact mul_le_mul (kit_le spinPart (false,k,a.2.2,b.2.2))
      (forward_bound x i c k a b) (norm_nonneg _) (kit_pos _).le
  · rw [norm_star]
    exact mul_le_mul (kit_le spinPart (true,k,a.2.2,b.2.2))
      (forward_bound x i c k b a) (norm_nonneg _) (kit_pos _).le

lemma vertex_support (x : Point m) (i c : Axis) (a b : Torus.State (cube m))
    (h : ¬ (a ∈ patch x i ∧ b ∈ patch x i)) :
    vertex (cube m) (pin x i c) a b = 0 := by
  rw [vertex_entry,neg_eq_zero]
  apply sum_eq_zero
  intro k _
  have p : ¬(a.1 = x ∧ k = i ∧ b.1 = step x i) := by
    rintro ⟨e,_,d⟩
    exact h (by simp [patch,e,d])
  have q : ¬(b.1 = x ∧ k = i ∧ a.1 = step x i) := by
    rintro ⟨e,_,d⟩
    exact h (by simp [patch,e,d])
  rw [directed,forward_entry,forward_entry,if_neg p,if_neg q]
  simp

#print axioms vertex_support
#print axioms vertex_bound

end YMCS.Torus.ParityClover.Grid.Cube
end
