import CloverShellTailQuotient
/-! The regular signed estimator has superpolynomial accuracy at every physical mark with a polynomially bounded true expectation. -/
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

lemma cap_rate (l : ℕ+) (ρ F : ℝ) :
    allowance l ρ F = Real.exp (-(Forest.rejectionRate l (ρ/8) * F)) ∧
    gain l ρ F = Real.exp (-(Forest.rejectionRate l (ρ/16) * F)) := by
  unfold allowance gain Forest.rejectionRate
  constructor <;> congr 1 <;> ring

theorem sharp_signed (r : Regime p m₀ ρ) (t : MaskedWindow p m₀ ρ L)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (pC : 0 ≤ C)
    (b : ∀ᶠ i in G, (Q i).a^j * ‖expectation (beta 1 (Q i).a) k (T i)‖ ≤ C) :
    Rapid Q G (fun i => expectation (beta 1 (Q i).a) k (T i) -
      localRatio p m₀ ρ θ (Q i) (T i)) := by
  have u : Tendsto Q G (aligned l θ L) :=
    tendsto_inf.mpr ⟨x,tendsto_principal.mpr d⟩
  have f := (u.eventually (t θ a c)).mono fun i e => local_errors e r.saving (h i)
  have y := positive_rate l r.saving
  simp only [local_ratio_eq]
  refine Rapid.quotient x ?_ ?_ pC b
  · intro m
    filter_upwards [f,price_small r.two (show 0 < priceRate l ρ / 8 by positivity) a c w x d 2 0 m,
      price_small r.two (show 0 < priceRate l ρ / 16 by positivity) a c w x d 2 0 m] with i e g z
    refine e.1.trans ?_
    rw [stopLoss,(cap_rate ..).1,(cap_rate ..).2]
    simp only [pow_zero,div_one] at g z
    linarith only [g,z]
  intro m
  filter_upwards [f,price_small r.two (show 0 < priceRate l ρ / 8 by positivity) a c w x d 2 0 m]
    with i e g
  refine e.2.trans ?_
  rw [(cap_rate ..).1]
  simpa only [pow_zero,div_one] using g

end MarkFlow

end YMCS.Marked.Shell
end
