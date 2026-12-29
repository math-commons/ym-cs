import CloverShellLayoutPeel
/-! Realise the complete row without sorting the marked indices and without divisibility restrictions on its length. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {S A : Finset (Fin n)} {u : Fin n → Probe} {z : Fin n → ℝ} {x : Fin n → ℕ}
variable {e : Axis} {π : Perm}

theorem row_sweep (h : 0 < s) (l : ∀ j ∈ S, b ≤ x j)
    (q : ∀ j ∈ S, (r+1)*(x j-b+1) < s) (a : UniformSlices r S x u z P) :
    Segment r s P (sweep r b S x u) S.card (∑ j ∈ S, z j) := by
  induction s using Nat.strong_induction_on generalizing b S with
  | h s ih =>
    rcases S.eq_empty_or_nonempty with d|d
    · subst S
      refine ⟨.blank (s-1),by rw [Stack.steps,Nat.sub_add_cancel h],?_,?_⟩
      · apply same
        intro U
        simp [sweep,together,Stack.probeAt,Torus.Bridge.Strip.Mask.empty]
      simpa using (RowAt.blank (P:=P) (r:=r) (s-1))
    obtain ⟨p,w⟩ := d
    have k := q p w
    rw [Nat.mul_add,Nat.mul_one] at k
    let R := S.filter fun j => ¬x j = b
    have y : R ⊆ S := filter_subset _ _
    have c : ∀ j ∈ R, b+1 ≤ x j := by
      intro j e
      obtain ⟨g,v⟩ := mem_filter.mp e
      have := l j g
      omega
    have t : ∀ j ∈ R, (r+1)*(x j-(b+1)+1) < s-(r+1) := by
      intro j e
      have g := q j (y e)
      have := c j e
      rw [Nat.mul_add,Nat.mul_one] at g
      rw [show x j-(b+1)+1 = x j-b by omega]
      omega
    have right := ih (s-(r+1)) (by omega) (by omega) c t
      (fun A z => a A (z.trans y))
    have left := first_slot (j:=b) a (filter_subset (fun j => x j = b) S)
      (fun _ v => (mem_filter.mp v).2)
    have g := left.stitch right
    unfold R at g
    rw [Nat.add_sub_of_le (by omega : r+1 ≤ s),card_filter_add_card_filter_not,
      sum_filter_add_sum_filter_not] at g
    rw [split_sweep _ _ l]
    exact g

end Unpaired

end YMCS.Marked.Shell
end
