import CloverShellLayoutSeparated
/-! Combine any subset of marked tests, leaving the remaining positions unspecified. -/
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

def together (S : Finset (Fin n)) (u : Fin n → Probe) : Probe where
  f U := ∏ j ∈ S, (u j).f U
  meas := by
    apply Finset.measurable_prod
    intro j _
    exact (u j).meas
  pos _ := prod_nonneg fun j _ => (u j).pos _
  hi _ := prod_le_one (fun j _ => (u j).pos _) (fun j _ => (u j).hi _)

lemma combine_block (w : ∀ j ∈ S, block r e (u j)) : block r e (together S u) := by
  intro U V a
  exact prod_congr rfl fun j h => w j h U V a

lemma combine_wire (π : Perm) (S : Finset (Fin n)) (u : Fin n → Probe) :
    together S (fun j => relabel π (u j)) = relabel π (together S u) := by
  apply same
  intro U
  rfl

lemma together_one (p : Fin n) (u : Fin n → Probe) : together {p} u = u p := by
  apply same
  intro U
  simp [together]

def UniformSlices (r : ℕ) (S : Finset (Fin n)) (x : Fin n → ℕ) (u : Fin n → Probe)
    (z : Fin n → ℝ) (P : Probe → ℕ → ℝ → Prop) :=
  ∀ A ⊆ S, ∀ j, (∀ p ∈ A, x p = j) → A.Nonempty →
    block r 2 (together A u) ∧ P (together A u) A.card (∑ p ∈ A, z p)

end Unpaired

end YMCS.Marked.Shell
end
