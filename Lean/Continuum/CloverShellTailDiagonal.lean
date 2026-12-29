import CloverShellTailArms
/-! Equivalent first estimate with no full unmasked expectation even in the reference term. -/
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

open Torus.Bridge.Chart
def BoxFirst (l : ℕ+) (θ : ℝ) (H : Reading) :=
  ∀ L ∈ sizes, ∃ z : ℝ, ∀ S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L),
    rect_size S A E = L → rect_size U V W = (fun _ => 1) →
    MultipleCounts S A E (radixStep l.val θ) → MultipleCounts U V W (radixStep l.val θ) →
    Tendsto (boxValue S A E U V W H) (approach thermalNode L) (𝓝 (z:ℂ))

lemma box_iff {H : Reading} {m : ℕ} (u : Across l θ m H)
    (g : 1 < l.val) (a : 0 ≤ θ) (c : θ < 1) :
    FirstEstimate m ↔ BoxFirst l θ H := by
  obtain ⟨j,v⟩ := radix_scale g a c 3
  rw [sparse_iff m (j:=j) (M:=radixStep l.val θ) (fun L _ => v L)]
  constructor <;> intro h L w <;> obtain ⟨z,t⟩ := h L w <;> refine ⟨z,?_⟩ <;>
    intro S A E U V W b f x y
  · exact (pair_transfer S A E U V W u w b f x y).mp (t S A E U V W b f x y)
  exact (pair_transfer S A E U V W u w b f x y).mpr (t S A E U V W b f x y)

lemma across_plain (r : Regime p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) : Across l θ 0 (plainRead p₀ m₀ ρ θ) := by
  intro L w
  have x : Tendsto id (aligned l θ L) (approach thermalNode L) := tendsto_id.mono_left inf_le_left
  exact full_plain r tr a c w x (tendsto_principal.mp
    (tendsto_id.mono_left (show aligned l θ L ≤
      Filter.principal {q | Divisible l θ q} from inf_le_right)))

end MarkFlow

end YMCS.Marked.Shell
end
