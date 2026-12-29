import CloverShellTailSharp
/-! The uncorrected integral with a flat condition at every grid has negligible error in all polynomial units at level zero. -/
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

theorem regular_rapid {p : Setup l τ 0} (r : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (b : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K) :
    Rapid Q G (fun i => expectation (beta 1 (Q i).a) 0 (T i) -
      regularRead p m₀ ρ θ (Q i) (T i)) := by
  intro m₁
  have g := price_small r.two r.saving a c w x d (7*K) j m₁
  have y := parent_limit r.two a c w x d
  filter_upwards [available r tr a c w x d,y.eventually (r.funded w),b,g] with i t m l₁ u₁
  obtain ⟨J,z⟩ := t.choose_spec.2
  have v := pow_pos (Q i).pos j
  have e := masked_read z r m (div_pos u v) (h i) (fun U =>
    (le_div_iff₀ v).mpr (by rw [mul_comm]; exact l₁ U))
  have y₀ := norm_pos_iff.mpr (grid_nz 0 (Q i))
  rw [zero_reference] at e
  rw [regularRead,dif_pos t]
  refine e.trans (le_trans (le_of_eq ?_) u₁)
  field_simp

def plainRead (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (T : Field q.sides → ℂ) :=
  regularRead p m₀ ρ θ q T / regularRead p m₀ ρ θ q (fun _ => 1)

lemma expectation_one (k : ℤ) (q : Mesh 1) :
    expectation (beta 1 q.a) k (fun _ : Field q.sides => 1) = 1 := by
  simp only [expectation,mul_one]
  exact div_self (grid_nz k q)

end MarkFlow

end YMCS.Marked.Shell
end
