import CloverShellCoarseEvery
/-! Joint equivalence for all signs of the level under simultaneous mesoscopic restrictions on both conditions. -/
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

theorem fixed_blocks (k : ℤ) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔
      SparseEstimate k.natAbs (powerStride θ) ∧ Restricted θ k.natAbs univ := by
  obtain ⟨h,v⟩ := any_power a b 3
  rw [reduced_abs k hg hR,sparse_iff _ (j:=h) (fun L _ => v L),sparse_all _ a b]

def SparseWords (θ : ℝ) (l : ℕ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n, ∃ z,
    Tendsto (reducedWord l p) (sparseNode θ univ X) (𝓝 z)

theorem sparse_words (l : ℕ) (θ : ℝ) : Restricted θ l univ ↔ SparseWords θ l := by
  constructor
  · intro h n v p X x
    obtain ⟨z,t⟩ := h n v p X x
    have d := (separated_difference l x (by omega) p).mono_left (sparse_le θ univ X)
    have a := t.sub d
    simp only [sub_sub_cancel,sub_zero] at a
    exact ⟨z,a⟩
  intro h n v p X x
  obtain ⟨z,t⟩ := h n v p X x
  have d := (separated_difference l x (by omega) p).mono_left (sparse_le θ univ X)
  have a := d.add t
  simp only [sub_add_cancel,zero_add] at a
  exact ⟨z,a⟩
end Unpaired

end YMCS.Marked.Shell
end
