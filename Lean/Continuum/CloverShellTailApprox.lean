import CloverShellTailPrice
/-! At level zero every intermediate exterior can be removed along arbitrary growing divisible grids. -/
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

def regularRead (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (T : Field q.sides → ℂ) :=
  if h : ∃ A, Available p m₀ ρ θ q A then retainedRead p q (h.choose.trim p.r₀) T else 0

theorem regular_limit {p : Setup l τ 0} (r : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (b : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K) :
    Tendsto (fun i => expectation (beta 1 (Q i).a) 0 (T i) -
      regularRead p m₀ ρ θ (Q i) (T i)) G (𝓝 0) := by
  have g := (sparse_decay r.two r.saving a c w x d j).const_mul (7*K)
  rw [mul_zero] at g
  have y := parent_limit r.two a c w x d
  refine squeeze_zero_norm' ?_ g
  filter_upwards [available r tr a c w x d,y.eventually (r.funded w),b] with i t m l₁
  obtain ⟨J,z⟩ := t.choose_spec.2
  have v := pow_pos (Q i).pos j
  have e := masked_read z r m (div_pos u v) (h i) (fun U =>
    (le_div_iff₀ v).mpr (by rw [mul_comm]; exact l₁ U))
  have y₀ := norm_pos_iff.mpr (grid_nz 0 (Q i))
  rw [zero_reference] at e
  rw [regularRead,dif_pos t]
  refine e.trans_eq ?_
  field_simp

end MarkFlow

end YMCS.Marked.Shell
end
