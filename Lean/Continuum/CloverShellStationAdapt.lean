import CloverShellStationSequence
/-! The numerator, its normalization and the relative error can use a different rule on every grid. -/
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

def adaptRatio (z₀ : Mesh 1 → Protection) (p : Setup l τ k)
    (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) := coreRatio (z₀ q) p m₀ ρ θ q

theorem adapt_rapid (z₀ : Mesh 1 → Protection) (r : Regime p₀ m₀ ρ) (y : FaceRange p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (b : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K) :
    Rapid Q G (fun i => expectation (beta 1 (Q i).a) 0 (T i) -
      coreRead (z₀ (Q i)) p₀ m₀ ρ θ (Q i) (T i)) := by
  intro n
  filter_upwards [uniform_core r y tr a c w x d T h u b n] with i g
  simpa only [weight_zero] using g (z₀ (Q i))

theorem sharp_adapt (z₀ : Mesh 1 → Protection) (r : Regime p₀ m₀ ρ) (y : FaceRange p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (g : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K)
    (pC : 0 ≤ C) (b : ∀ᶠ i in G, (Q i).a^m * ‖expectation (beta 1 (Q i).a) 0 (T i)‖ ≤ C) :
    Rapid Q G (fun i => expectation (beta 1 (Q i).a) 0 (T i) -
      adaptRatio z₀ p₀ m₀ ρ θ (Q i) (T i)) := by
  unfold adaptRatio coreRatio
  refine Rapid.quotient x (adapt_rapid z₀ r y tr a c w x d T h u g) ?_ pC b
  have e := adapt_rapid z₀ r y tr a c w x d (fun _ _ => 1) (fun _ => continuous_const)
    zero_lt_one (j:=0) (Eventually.of_forall fun _ _ => by simp)
  intro m₁
  filter_upwards [e m₁] with i v
  rw [norm_sub_rev]
  rwa [expectation_one] at v

end MarkFlow

end YMCS.Marked.Shell
end
