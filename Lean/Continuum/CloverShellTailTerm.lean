import CloverShellTailDiagonal
/-! Any missing slot in a moment expansion supplies a small scalar factor that pays for the whole remaining product. -/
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

lemma missing_slot {B : ι → ℂ} {v : ι → Fin n → ℂ} (x : Tendsto Q G (approach thermalNode L))
    (h : ∀ j, Rapid Q G (fun i => v i j)) (f : Finset (Fin n)) (y : f.Nonempty)
    (d : ∀ᶠ i in G, (Q i).a^m * ‖B i‖ ≤ 1) :
    Tendsto (fun i => B i * ∏ j ∈ f, -v i j) G (𝓝 0) := by
  obtain ⟨j,e⟩ := y
  have t : Tendsto (fun i => B i * -v i j) G (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((spacing L).comp x)
    filter_upwards [h j (m+1),d] with i b c
    rw [norm_mul,norm_neg]
    rw [pow_succ] at b
    refine (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans ?_
    rw [← mul_assoc,mul_comm ‖B i‖]
    exact mul_le_of_le_one_left (Q i).pos.le c
  have g := tendsto_finsetProd (f.erase j) (fun k _ => ((h k).zero x).neg)
  have u := t.mul g
  rw [zero_mul] at u
  refine u.congr (fun i => ?_)
  change B i * -v i j * (∏ k ∈ f.erase j, -v i k) = _
  rw [mul_assoc,mul_prod_erase _ (fun k => -v i k) e]

end MarkFlow

end YMCS.Marked.Shell
end
