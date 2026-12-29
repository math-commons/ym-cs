import CloverShellCoarseLift
/-! First condition of the fixed-torus criterion on a grid with growing common blocks. -/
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
def SparseEstimate (l : ℕ) (M : Mesh 1 → ℕ) :=
  ∀ L ∈ sizes, ∃ z : ℝ, ∀ S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L),
    rect_size S A E = L → rect_size U V W = (fun _ => 1) →
    MultipleCounts S A E M → MultipleCounts U V W M →
    Tendsto (pairValue S A E U V W l) (approach thermalNode L) (𝓝 (z:ℂ))

theorem sparse_necessary {l : ℕ} (M : Mesh 1 → ℕ) (h : FirstEstimate l) :
    SparseEstimate l M := by
  intro L w
  obtain ⟨z,v⟩ := h L w
  obtain ⟨y,t⟩ := h (fun _ => 1) (fun _ => one_pos)
  refine ⟨z-y,?_⟩
  intro S A E U V W a c _ _
  have r := rect_limit S A E (spacing L)
  have u := rect_limit U V W (spacing L)
  rw [a] at r
  rw [c] at u
  rw [pair_eq,Complex.ofReal_sub]
  exact ((v.ofReal.comp r).congr (f₂:=armResponse S A E l (diag 0))
    (fun q => first_real l (rectangle S A E q))).sub
      ((t.ofReal.comp u).congr (fun q => first_real l (rectangle U V W q)))

theorem sparse_iff (l : ℕ) {M : Mesh 1 → ℕ} {j : ℕ}
    (a : ∀ L ∈ sizes, SparseScale L M 3 (j+1)) : FirstEstimate l ↔ SparseEstimate l M := by
  refine ⟨sparse_necessary M,?_⟩
  intro h L w
  obtain ⟨z,v⟩ := h L w
  refine ⟨z,full_of_counts w ?_⟩
  intro S A E t _ _ _
  have u := sparse_lift S A E (referenceArm L) (referenceArm L) (referenceArm L)
    l (a L w) v t (by funext j; fin_cases j <;> rfl)
  rw [pair_eq,ref_null,sub_zero] at u
  exact u

theorem fixed_sparse (k : ℤ) {M : Mesh 1 → ℕ} {j : ℕ}
    (u : ∀ L ∈ sizes, SparseScale L M 3 (j+1)) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ SparseEstimate k.natAbs M ∧
      (∀ r : ℕ, 2 ≤ r → ∀ p : Fin r → Label, Settles (reducedWord k.natAbs p)) := by
  rw [reduced_abs k hg hR,sparse_iff _ u,levels_iff]
end Unpaired

end YMCS.Marked.Shell
end
