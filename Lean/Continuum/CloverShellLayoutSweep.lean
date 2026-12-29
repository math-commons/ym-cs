import CloverShellLayoutTravel
/-! Lay out any coordinate of a finite set of occupied cells, retaining exact heights and cardinalities. -/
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

def march (r : ℕ) (e : Axis) (x : Fin n → ℕ) (u : Fin n → Probe) :=
  fun j => walk e ((r+1)*x j) (u j)

lemma march_wire (h : π e = 2) (r : ℕ) (S : Finset (Fin n)) (x : Fin n → ℕ)
    (u : Fin n → Probe) :
    relabel π (together S (march r e x u)) = sweep r 0 S x (fun j => relabel π (u j)) := by
  rw [← combine_wire]
  simp only [march,walk_step h,sweep,Nat.sub_zero]

theorem march_across (h : π e = 2) (w : S.Nonempty)
    (l : ∀ j ∈ S, (r+1)*(x j+1)+2*i < s)
    (b : ∀ j ∈ S, block r e (u j))
    (v : ∀ A ⊆ S, ∀ j, (∀ p ∈ A, x p = j) → A.Nonempty →
      P (together A u) A.card (∑ p ∈ A, z p)) :
    Across π r i s P (together S (march r e x u)) S.card (∑ j ∈ S, z j) := by
  obtain ⟨j,q⟩ := w
  have a := l j q
  have o : UniformSlices r S x (fun j => relabel π (u j)) z
      (fun g => P (relabel π.symm g)) := by
    intro A t m p y
    simp only [combine_wire,undo]
    have h₀ := (combine_block (S:=A) (u:=u) (fun j u => b j (t u))).rename π
    rw [h] at h₀
    exact ⟨h₀,v A t m p y⟩
  obtain ⟨y,d,g,c⟩ := row_sweep (b:=0) (show 0 < s-2*i by omega)
    (fun _ _ => Nat.zero_le _) (fun j t => by rw [Nat.sub_zero]; have := l j t; omega) o
  unfold Across
  rw [march_wire h]
  exact ⟨y,by omega,g,c⟩

end Unpaired

end YMCS.Marked.Shell
end
