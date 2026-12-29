import CloverShellCoarseWordRecovery
/-! Equivalence to signed block averages over the original separated approach filters. -/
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

def AverageWords (θ : ℝ) (l : ℕ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n, ∃ z : ℂ, ∃ δ : ℝ, 0 < δ ∧
    ∃ (y : ∀ q : Observation 1 n, Site q.grid.sides) (v w : Observation 1 n → Fin n → Index),
      (∀ᶠ q : Observation 1 n in approach fieldNode X, Aligned (2*blocks δ q.grid) q.node (y q) (v q) (w q)) ∧
      ∀ j : ℕ, Tendsto (fun q : Observation 1 n => blockAvg (powerStride θ q.grid)
        (insertedSignal (Q:=id) l p y q) j) (approach fieldNode X) (𝓝 z)

theorem average_words_iff (l : ℕ) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) :
    SeparatedProducts l ↔ AverageWords θ l := by
  constructor
  · intro h n u p X x
    obtain ⟨z,t⟩ := h n u p X x
    obtain ⟨δ,g,y,v,w,e⟩ := choose_strips (Q:=id) x tendsto_id
    exact ⟨z,δ,g,y,v,w,e,inserted_averages a b x tendsto_id y p t⟩
  intro h n u p X x
  obtain ⟨z,δ,g,y,v,w,e,t⟩ := h n u p X x
  exact ⟨z,recover_inserted (Q:=id) a b x tendsto_id y p (by omega) g e t⟩
end Unpaired

end YMCS.Marked.Shell
end
