import CloverShellStationExpression
/-! Both requested clover quantities have the same physical window history, including each individual mean and every centered product. -/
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
open Torus.Vacuum.Slice

open Forest (Tall)
variable {r b : ℝ} {hr : 0 ≤ r} {plan₀ : Sequence l τ hr b t}
variable {win : Window l M} {δ : ℝ}

open Angular
variable {Y : Window l M} {s₁ : Layer t} {w : Allowance}
variable {R₀ : Field (Torus.Cells.fine l M) → ℝ} {E₀ : Branch l M β τ R₀}
variable {T₀ B₀ : Field (Torus.Cells.fine l M) → ℂ}

def BothMarks (plan₀ : Sequence l τ hr b t) (ε : ℝ) (p : Setup l τ k)
    (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (j : ℕ) :=
  let o := parentAt l θ q
  let F := beta 1 o.a
  let H := stationRatio plan₀ ε p m₀ ρ θ
  ∃ A Z, MixedRead plan₀ ε j (density (beta 1 q.a) k) (gridDepth l.val θ q) o.sides F A Z ∧
    Expresses plan₀ ε p m₀ ρ θ q j A Z (diagonalMark k q) ∧
    (∀ x P, Expresses plan₀ ε p m₀ ρ θ q j A Z (fun V => Torus.Y (beta 1 q.a) V x P)) ∧
    (∀ n (P : Fin n → Label) (x : Fin n → Site q.sides),
      Expresses plan₀ ε p m₀ ρ θ q j A Z (blockWord H q P x))

theorem stationary_marks (reg : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀) (good : Expands plan₀ ε)
    (a : 0 < θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) :
    Tendsto (fun i => chosenDepth plan₀ ε p m₀ ρ θ (Q i)) G atTop ∧
    ∀ᶠ i in G, BothMarks plan₀ ε p m₀ ρ θ (Q i)
      (chosenDepth plan₀ ε p m₀ ρ θ (Q i)) := by
  refine ⟨chosen_grows reg tr good a c w x d,?_⟩
  filter_upwards [chosen_works reg tr good a c w x d] with i z
  obtain ⟨A,Z,h,_,u⟩ := expressions reg.base z
  exact ⟨A,Z,h,u _ (invariant_diagonal _ _),fun x P => u _ (invariant_clover _ x P),
    fun n P x => u _ (invariant_centered _ _ P x)⟩

end MarkFlow

end YMCS.Marked.Shell
end
