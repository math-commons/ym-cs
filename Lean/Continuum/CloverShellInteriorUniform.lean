import CloverShellInteriorCoreRead
/-! The microscopic error threshold is independent of all choices outside the core. -/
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
theorem uniform_core (r : Regime p m₀ ρ) (y : FaceRange p m₀ ρ) (tr : Tracing p γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (b : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K) :
    ∀ n : ℕ, ∀ᶠ i in G, ∀ z₀ : Protection,
      ‖weightedErr k (Q i) (coreRead z₀ p m₀ ρ θ) (T i)‖ ≤ (Q i).a^n := by
  intro n
  obtain ⟨P,g,z⟩ := power_sparse r.two a c w x d (3*K) j n
  have m := parent_limit r.two a c w x d
  filter_upwards [available r tr a c w x d,m.eventually (y.tube r g w),b,z]
    with i t l₁ v q z₀
  have e := pow_pos (Q i).pos j
  have k := core_bound z₀ t r.two g l₁ (div_pos u e) (h i)
    (fun U => (le_div_iff₀ e).mpr (by rw [mul_comm]; exact v U))
  refine k.trans (le_trans (le_of_eq ?_) q)
  ring

theorem core_rapid (z₀ : Protection) (r : Regime p₀ m₀ ρ) (y : FaceRange p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (b : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K) :
    Rapid Q G (fun i => expectation (beta 1 (Q i).a) 0 (T i) -
      coreRead z₀ p₀ m₀ ρ θ (Q i) (T i)) := by
  intro n
  filter_upwards [uniform_core r y tr a c w x d T h u b n] with i g
  simpa only [weight_zero] using g z₀
end MarkFlow

end YMCS.Marked.Shell
end
