import CloverShellInteriorExchange
/-! On every aligned fixed-period sequence the terminal frame works for all possible lengths, including the actual selected depth. -/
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
open Real
variable {P : ℝ}
variable {rule : Protection}

lemma tall_approach (w : L ∈ sizes) (m : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, Forest.Tall m q.sides := by
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  obtain ⟨δ,j,y⟩ := floor_limit w x
  filter_upwards [y,(large_beta (spacing L)).eventually (higher m j)] with q b h i
  exact_mod_cast h.trans (b i)

theorem core_framed (hl : 32 ≤ l.val) (v : 0 < t)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) :
    ∀ᶠ i in G, let o := parentAt l θ (Q i); ∀ V : Field o.sides, V ∈ Laws.flatSet o.sides (radius (beta 1 o.a)) →
        ∃ g : Frames o.sides, ∀ n, Forest.Framed l t n (beta 1 o.a) V g := by
  obtain ⟨m,h⟩ := Forest.small_history hl v
  have y := parent_limit (by omega) a c w x d
  filter_upwards [y.eventually (tall_approach w m),
    y.eventually ((large_beta (spacing L)).eventually h)] with i b e
  exact e b

end MarkFlow

end YMCS.Marked.Shell
end
