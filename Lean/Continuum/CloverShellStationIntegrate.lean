import CloverShellStationRead
/-! A complete product of conditioned Gaussians for an arbitrary marked input known only on the preceding physical region. -/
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

def highIntegral (F ε : ℝ)
    (h : WindowStep w s₁.next E₀ Y (√F)⁻¹ (widthAt ε F))
    (T : Field (Torus.Cells.fine l M) → ℂ) (V : Field M) :=
  if v : V ∈ region M s₁.next then
    let W := Classical.choice (h.forms V v)
    stationaryFactor volume W (√F)⁻¹ (F^ε) •
      ∫ X, restoreGaussian X • (haarSin (Slice.offset W (√F)⁻¹ X) •
        (kernel l M (F/τ) (Comparison.displaced W (√F)⁻¹ X) V •
          T (Comparison.displaced W (√F)⁻¹ X))) ∂YMCS.Conditioned.product volume (F^ε)
  else 0

theorem high_value (f : 0 < F) (h : WindowStep w s₁.next E₀ Y (√F)⁻¹ (widthAt ε F))
    (p : Admitted T₀) (e : ∀ U ∈ region (Torus.Cells.fine l M) w, T₀ U = B₀ U)
    (V : Field M) (v : V ∈ region M s₁.next) :
    Y.cut.applyK (F/τ) T₀ V = highIntegral F ε h B₀ V := by
  let Z := Classical.choice (h.forms V v)
  have n := h.exact V v Z
  have d := n.identifies
  rw [width_ratio ε f] at d
  have b := Real.rpow_pos_of_pos f ε
  rw [Identifies.integral volume d (by positivity) b p,highIntegral,dif_pos v]
  congr 1
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) volume b] with X x
  rw [e _ (n.high X (by rw [width_ratio ε f]; exact x))]

end MarkFlow

end YMCS.Marked.Shell
end
