import CloverShellAcceptedSparse
/-! At zero level the actual error of a polynomial-size insertion tends to zero on the aligned meshes, with the full vacuum normalization. -/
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

lemma Available.error {p : Setup l τ 0} (t : ∃ A, Available p m₀ ρ θ q A)
    (h : Continuous T₁) (u : 0 < K) (b : ∀ U, q.a^j * ‖T₁ U‖ ≤ K) :
    ‖expectation (beta 1 q.a) 0 T₁ - stoppedRead p m₀ ρ θ q T₁‖ ≤
      2 * K * (Real.exp (-(Forest.rejectionRate l ρ * beta 1 (parentAt l θ q).a)) / q.a^j) := by
  have v := pow_pos q.pos j
  have e := impose_zero t.choose_spec.1 (div_pos u v) h (fun U =>
    (le_div_iff₀ v).mpr (by rw [mul_comm]; exact b U))
  have z := retained_bound p q t.choose h 0
  simp only [sub_zero] at z
  rw [stoppedRead,dif_pos t]
  refine (z.trans e).trans_eq ?_
  ring

theorem stopped_limit {p : Setup l τ 0} (r : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (b : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K) :
    Tendsto (fun i => expectation (beta 1 (Q i).a) 0 (T i) -
      stoppedRead p m₀ ρ θ (Q i) (T i)) G (𝓝 0) := by
  have g := (sparse_decay r.two r.saving a c w x d j).const_mul (2*K)
  rw [mul_zero] at g
  exact squeeze_zero_norm' ((available r tr a c w x d).and b |>.mono fun i v =>
    Available.error v.1 (h i) u (v.2)) g

end MarkFlow

end YMCS.Marked.Shell
end
