import CloverShellFailRateDivide
/-! Control uniformly over the route, total depth, terminal shapes and all marks in a fixed pointwise band. -/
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

def FrontBound (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (j : ℕ) (q : Mesh 1)
    (T : Field q.sides → ℂ) (K : ℝ) :=
  ∀ {M : Shape} {n : ℕ} {F : ℝ} {J : Laws M} {A : Channel q.sides M},
    Eligible p m₀ ρ n F q J A → front (q:=q) k j A T ≤ j * K * q.a

theorem Regime.physical {j : ℕ} (r : Regime p m₀ ρ) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (g : Inside p ρ j L) (d : ℕ) :
    ∀ᶠ i in G, ∀ K : ℝ, 0 < K → ∀ T : Field (Q i).sides → ℂ, Continuous T →
      (∀ U, (Q i).a^d * ‖T U‖ ≤ K) → FrontBound p m₀ ρ j (Q i) T K := by
  filter_upwards [r.margin w x g d] with i y K h T a b M n F J A e
  have u := pow_pos (Q i).pos d
  have t := e.paid r a (div_pos h u) (fun U => (le_div_iff₀ u).mpr
    (by rw [mul_comm]; exact b U)) j
  refine t.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y
    (Nat.cast_nonneg j)) (div_pos h u).le).trans_eq ?_)
  field_simp

end MarkFlow

end YMCS.Marked.Shell
end
