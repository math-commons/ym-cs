import CloverShellCoarsePermute
/-! Remove all three sparse restrictions, yielding the original separated-products condition. -/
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
variable {X : Samples n} {Q : ι → Observation 1 n} {J : ι → ℕ} {θ : ℝ} {l : ℕ} {z : ℂ}

lemma Restricted.drop {A : Finset Axis} (v : Restricted θ l (insert 2 A))
    (a : 0 ≤ θ) (b : θ < 1) : Restricted θ l A := by
  intro n u p X x
  obtain ⟨z,t⟩ := v n u p X x
  exact ⟨z,remove_time l a b x (by omega) p t⟩

lemma Restricted.clear (v : Restricted θ l univ) (a : 0 ≤ θ) (b : θ < 1) :
    Restricted θ l ∅ := by
  have s : Restricted θ l (insert 2 {0,1}) := by
    rw [show (insert 2 {0,1} : Finset Axis) = univ by decide]
    exact v
  have t : Restricted θ l (insert 2 {1}) :=
    (s.drop a b).rotate (by decide)
  have e : Restricted θ l (insert 2 ∅) :=
    (t.drop a b).rotate (by decide)
  exact e.drop a b

theorem sparse_all (l : ℕ) (a : 0 ≤ θ) (b : θ < 1) :
    SeparatedProducts l ↔ Restricted θ l univ := by
  constructor
  · intro h n u p X x
    obtain ⟨z,t⟩ := h n u p X x
    exact ⟨z,t.mono_left (sparse_le _ _ _)⟩
  intro h n u p X x
  obtain ⟨z,t⟩ := h.clear a b n u p X x
  have w : sparseNode θ ∅ X = approach fieldNode X := by simp [sparseNode]
  rw [w] at t
  exact ⟨z,t⟩
end Unpaired

end YMCS.Marked.Shell
end
