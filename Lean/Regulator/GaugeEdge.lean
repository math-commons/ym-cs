import GaugeGrid
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

variable (P : Grid M h)

def tick (i : Axis) : Box := Pi.single i 1

lemma Grid.shift (k : ℕ) (x : Site M) (i : Axis) :
    (P.origin k (Torus.step x i) = P.origin k x ∧
      P.delta k (Torus.step x i) = P.delta k x + tick i ∧
      P.height k x ≤ P.height k (Torus.step x i) + 1 ∧
      P.height k (Torus.step x i) ≤ P.height k x + 1) ∨
      (P.height k x = 0 ∧ P.height k (Torus.step x i) = 0) := by
  let y := Torus.step x i
  have one :
      (P.origin k y i = P.origin k x i ∧ P.delta k y i = P.delta k x i + 1 ∧
      (P.cell k x i).taper ≤ (P.cell k y i).taper + 1 ∧
      (P.cell k y i).taper ≤ (P.cell k x i).taper + 1) ∨
      (P.cell k x i).taper = 0 ∧ (P.cell k y i).taper = 0 := by
    have he : y i = x i + 1 := by simp [y,Torus.step]
    unfold origin delta cell
    rw [he]
    exact Loc.join _ _ P.pos
  rcases one with ⟨l,r,u,v⟩|⟨w,q⟩
  · left
    have stay (j : Axis) (e : j ≠ i) : P.origin k y j = P.origin k x j ∧
        P.delta k y j = P.delta k x j ∧ (P.cell k y j).taper = (P.cell k x j).taper := by
      have he : y j = x j := by simp [y,Torus.step,e]
      unfold origin delta cell
      rw [he]
      exact ⟨rfl,rfl,rfl⟩
    refine ⟨?_,?_,?_,?_⟩
    · funext j; by_cases e : j = i
      · subst j; exact l
      · exact (stay j e).1
    · funext j; by_cases e : j = i
      · subst j; simpa [tick] using r
      · simpa [tick,e] using (stay j e).2.1
    · obtain ⟨j,h⟩ := P.attained k y
      refine (P.below k x j).trans ?_
      change _ ≤ P.height k y + 1
      rw [h]
      by_cases e : j = i
      · subst j; exact u
      · rw [(stay j e).2.2]; omega
    · obtain ⟨j,h⟩ := P.attained k x
      refine (P.below k y j).trans ?_
      rw [h]
      by_cases e : j = i
      · subst j; exact v
      · rw [(stay j e).2.2]; omega
  · exact Or.inr ⟨Nat.eq_zero_of_le_zero ((P.below k x i).trans w.le),
      Nat.eq_zero_of_le_zero ((P.below k y i).trans q.le)⟩

end
end YMCS.Torus.GaugeCover
