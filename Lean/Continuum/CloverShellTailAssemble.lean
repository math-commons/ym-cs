import CloverShellTailTerm
/-! Summing over all proper subsets costs no inverse power beyond those in the known finite signed moments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}

lemma center_sum {B : ι → Finset (Fin n) → ℂ} {v : ι → Fin n → ℂ}
    (x : Tendsto Q G (approach thermalNode L))
    (h : ∀ j, Rapid Q G (fun i => v i j))
    (d : ∀ s : Finset (Fin n), ∀ᶠ i in G, (Q i).a^(4*s.card) * ‖B i s‖ ≤ 1) :
    Tendsto (fun i => assemble 1 (B i) (v i) - B i univ) G (𝓝 0) := by
  let S := (univ : Finset (Fin n)).powerset
  have u : (univ : Finset (Fin n)) ∈ S := mem_powerset.mpr (Subset.refl _)
  have a (s : Finset (Fin n)) (g : s ∈ S.erase univ) :
      Tendsto (fun i => B i s * ∏ j ∈ univ \ s, -v i j) G (𝓝 0) := by
    have y : (univ \ s).Nonempty :=
      sdiff_nonempty.mpr (fun e => (mem_erase.mp g).1 (Subset.antisymm (subset_univ _) e))
    exact missing_slot x h _ y (d s)
  have b := tendsto_finsetSum (S.erase univ) a
  simp only [sum_const_zero] at b
  refine b.congr fun i => ?_
  simp only [assemble,Complex.ofReal_one,one_pow,mul_one]
  rw [← add_sum_erase S (fun s => B i s * ∏ j ∈ univ \ s, -v i j) u]
  simp

end MarkFlow

end YMCS.Marked.Shell
end
