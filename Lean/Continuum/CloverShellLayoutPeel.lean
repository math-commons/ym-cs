import CloverShellLayoutStitch
/-! Factor the joint test at the next occupied or vacant slice of a row. -/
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

def sweep (r b : ℕ) (S : Finset (Fin n)) (x : Fin n → ℕ) (u : Fin n → Probe) :=
  together S (fun j => moveBy ((r+1)*(x j-b)) (u j))

lemma split_sweep (r : ℕ) (u : Fin n → Probe) (l : ∀ j ∈ S, b ≤ x j) :
    sweep r b S x u = follow r (together (S.filter fun j => x j = b) u)
      (sweep r (b+1) (S.filter fun j => ¬x j = b) x u) := by
  apply same
  intro U
  change (∏ j ∈ S, (u j).f (later ((r+1)*(x j-b)) U)) =
    (∏ j ∈ S.filter (fun j => x j = b), (u j).f U) *
      (∏ j ∈ S.filter (fun j => ¬x j = b), (u j).f
        (later ((r+1)*(x j-(b+1))) (later (r+1) U)))
  rw [← prod_filter_mul_prod_filter_not (s:=S) (fun j => x j = b)
    (fun j => (u j).f (later ((r+1)*(x j-b)) U))]
  congr 1
  · refine prod_congr rfl fun j a => ?_
    rw [(mem_filter.mp a).2,Nat.sub_self,Nat.mul_zero,later_zero]
  refine prod_congr rfl fun j a => ?_
  obtain ⟨d,y⟩ := mem_filter.mp a
  have e : x j-b = 1 + (x j-(b+1)) := by have := l j d; omega
  rw [double_later,e,Nat.mul_add,Nat.mul_one]

end Unpaired

end YMCS.Marked.Shell
end
