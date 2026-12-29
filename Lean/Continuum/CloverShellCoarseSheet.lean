import CloverShellCoarsePlaneMoving
/-! Arrange simultaneous and adjacent time marks in one transverse rectangular strip. -/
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
variable {S₀ : Finset (Fin n)} {u : Fin n → Probe} {z : Fin n → ℝ}
variable {v w : Fin n → Index} {h l : ℕ}

def sheet (r : ℕ) (v : Fin n → Index) (u : Fin n → Probe) :=
  march r 1 (fun j => v j 1) (march r 0 (fun j => v j 0) u)

lemma sheet_block (b : ∀ j d, block r d (u j)) :
    block r 2 (together S₀ (sheet r v u)) :=
  combine_block (fun j _ => side (by decide : (2:Axis) ≠ 1) _
    (side (by decide : (2:Axis) ≠ 0) _ (b j 2)))

theorem sheet_plate (a : S₀.Nonempty)
    (l₀ : ∀ j, (r+1)*(v j 0+1)+2*i < m) (l₁ : ∀ j, (r+1)*(v j 1+1)+2*i < b)
    (c : ∀ j d, block r d (u j))
    (g : ∀ A : Finset (Fin n), A.Nonempty → P (together A u) A.card (∑ p ∈ A, z p)) :
    Plate r i m b P (together S₀ (sheet r v u)) S₀.card (∑ p ∈ S₀, z p) := by
  refine march_across (by decide : second 1 = 2) a (fun j _ => l₁ j)
    (fun j _ => side (by decide : (1:Axis) ≠ 0) _ (c j 1)) ?_
  intro A _ j w ea
  refine march_across (by decide : first 0 = 2) ea (fun j _ => l₀ j) (fun j _ => c j 0) ?_
  exact fun X _ _ _ h => g X h
end Unpaired

end YMCS.Marked.Shell
end
