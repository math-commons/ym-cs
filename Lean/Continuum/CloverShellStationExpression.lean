import CloverShellStationCompute
/-! On the actual grid, one expression for the denominator works with all marks and all own centering terms. -/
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

def terminalValue (plan₀ : Sequence l τ hr b t) (j : ℕ) (F : ℝ) (U : Field M → ℂ) :=
  ∫ V in Laws.flatSet M (radius F),
    U (representative (Forest.slack l ((plan₀.book j).q/2) F) V) ∂prior M

def Expresses (plan₀ : Sequence l τ hr b t) (ε : ℝ) (p : Setup l τ k)
    (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (j : ℕ)
    (A : Channel q.sides (parentAt l θ q).sides) (Z : Field (parentAt l θ q).sides → ℂ)
    (T : Field q.sides → ℂ) :=
  let F := beta 1 (parentAt l θ q).a
  ∃ U, MixedRead plan₀ ε j (fun V => density (beta 1 q.a) k V * T V)
      (gridDepth l.val θ q) (parentAt l θ q).sides F A U ∧
    stationRatio plan₀ ε p m₀ ρ θ q T =
      terminalValue plan₀ j F U / terminalValue plan₀ j F Z

theorem expressions (hl : 32 ≤ l.val)
    (z : Installed plan₀ ε p m₀ ρ θ q j (chosenRule plan₀ ε p m₀ ρ θ q)) :
    let o := parentAt l θ q
    let F := beta 1 o.a
    ∃ A Z, MixedRead plan₀ ε j (density (beta 1 q.a) k) (gridDepth l.val θ q) o.sides F A Z ∧
      terminalValue plan₀ j F Z = capture A (radius F) (density (beta 1 q.a) k) ∧
      ∀ T, invariantTest T → Expresses plan₀ ε p m₀ ρ θ q j A Z T := by
  obtain ⟨f,A,g,v⟩ := station_values z
  have w := (invariant_one q.sides).insert (beta 1 q.a) k
  simp only [mul_one] at w
  obtain ⟨Z,r,e⟩ := g.capture hl f w
  refine ⟨A,Z,r,e.symm,fun T h => ?_⟩
  obtain ⟨U,u,d⟩ := g.capture hl f (h.insert (beta 1 q.a) k)
  exact ⟨U,u,(v T).trans (congrArg₂ (· / ·) d e)⟩

end MarkFlow

end YMCS.Marked.Shell
end
