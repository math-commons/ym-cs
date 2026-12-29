import CloverShellStationSigned
/-! Apply the positive-reference bound to both actual signed observables with their original centering, at every integer level. -/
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

theorem stationary_signed (y : FaceRange p m₀ ρ) (reg : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀) (good : Expands plan₀ ε)
    (a : 0 < θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i))
    (P : Fin n → Label) (u : ∀ i, Fin n → Site (Q i).sides) (m : ℕ) :
    ∀ᶠ i in G,
      ‖weightedErr k (Q i) (stationRaw plan₀ ε p m₀ ρ θ) (diagonalMark k (Q i))‖ ≤ (Q i).a^m ∧
      ‖weightedErr k (Q i) (stationRaw plan₀ ε p m₀ ρ θ)
        (productMark k (Q i) P (u i))‖ ≤ (Q i).a^m := by
  have e := x.eventually (global_marks k w)
  have f := station_error y reg tr good a c w x d (fun i => diagonalMark k (Q i))
    (fun i => diagonal_cont k (Q i)) (by norm_num : (0:ℝ) < 17) (j:=4) (e.mono fun _ z => z.1) m
  have g := station_error y reg tr good a c w x d (fun i => productMark k (Q i) P (u i))
    (fun i => product_cont k (Q i) P (u i)) (by positivity : (0:ℝ) < 17^n) (j:=4*n)
    (e.mono fun i z => z.2 _ P (u i)) m
  filter_upwards [f,g] with i h v using ⟨h.2,v.2⟩

end MarkFlow

end YMCS.Marked.Shell
end
