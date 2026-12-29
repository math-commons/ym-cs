import CloverShellStationClover
/-! Uniform in the selected stationary prefix, the signed numerator error is rapid on the positive reference scale. -/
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

def stationRaw (plan₀ : Sequence l τ hr b t) (ε : ℝ) (p : Setup l τ k)
    (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) :=
  coreRead (chosenRule plan₀ ε p m₀ ρ θ q) p m₀ ρ θ q

theorem station_error (y : FaceRange p m₀ ρ) (reg : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀) (good : Expands plan₀ ε)
    (a : 0 < θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i))
    (T : ∀ i, Field (Q i).sides → ℂ) (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (b₀ : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K) (m : ℕ) :
    ∀ᶠ i in G,
      Installed plan₀ ε p m₀ ρ θ (Q i) (chosenDepth plan₀ ε p m₀ ρ θ (Q i))
        (chosenRule plan₀ ε p m₀ ρ θ (Q i)) ∧
      ‖weightedErr k (Q i) (stationRaw plan₀ ε p m₀ ρ θ) (T i)‖ ≤ (Q i).a^m := by
  filter_upwards [chosen_works reg tr good a c w x d,uniform_core reg y tr a.le c w x d T h u b₀ m]
    with i z e
  exact ⟨z,e (chosenRule plan₀ ε p m₀ ρ θ (Q i))⟩

theorem station_raw_value (hl : 32 ≤ l.val)
    (z : Installed plan₀ ε p m₀ ρ θ q j (chosenRule plan₀ ε p m₀ ρ θ q))
    {T : Field q.sides → ℂ} (h : invariantTest T) :
    let o := parentAt l θ q
    let F := beta 1 o.a
    ∃ A U, MixedRead plan₀ ε j (fun V => density (beta 1 q.a) k V * T V)
        (gridDepth l.val θ q) o.sides F A U ∧
      stationRaw plan₀ ε p m₀ ρ θ q T = terminalValue plan₀ j F U / num q k := by
  obtain ⟨e,f,v⟩ := z
  obtain ⟨U,u,d⟩ := v.capture hl f (h.insert (beta 1 q.a) k)
  refine ⟨_,U,u,?_⟩
  simp only [stationRaw,coreRead,dif_pos e,d,terminalValue]

end MarkFlow

end YMCS.Marked.Shell
end
