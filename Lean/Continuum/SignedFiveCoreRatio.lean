import SignedFiveCoreIntegral
/-! Cancellation of the original partition function in the selected measurements. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

variable {R P : Selection}

variable {H : Field (Cells.fine o M) → ℂ}

theorem retained_ratio (p : 0 < τ)
    (e : q.sides = Cells.fine o M)
    (h : Integrable (fun U => density (beta 1 q.a) k U * H U) (prior _)) :
    filteredLaw (beta 1 q.a) k (compatibleTest o (Cells.fine o M) (fun M => coreGate o M q p)) H =
      coreIntegral o M q k τ H / coreIntegral o M q k τ (fun _ => 1) := by
  have a := integ (N:=Cells.fine o M) (beta 1 q.a) k (F:=fun _ => 1) measurable_const
    (fun _ => norm_one.le)
  rw [compatible_yes,filteredLaw,weighedZ,core_integral p h,core_integral p (q:=q) a]
  have b := grid_nz k q
  rw [e] at b
  exact div_div_div_cancel_right₀ b _ _

theorem core_nonzero (k : ℤ) (p : 0 < τ) (h : L ∈ sizes) (o : ℕ+) :
    ∀ᶠ q in approach thermalNode L, ∀ M, q.sides = Cells.fine o M →
      coreIntegral o M q k τ (fun _ => 1) ≠ 0 := by
  filter_upwards [(reliable_core o k p).live h] with q v M e
  have a (N : Shape) (e : q.sides = N) :
      1/2 ≤ ‖weighedZ (beta 1 q.a) k (compatibleTest o N (fun M => coreGate o M q p))‖ := by
    subst N
    exact v
  have b := a _ e
  rw [compatible_yes,weighedZ,core_integral p (q:=q)
    (integ _ _ measurable_const (fun _ => norm_one.le))] at b
  intro g
  rw [g,zero_div,norm_zero] at b
  norm_num at b

end YMCS.Marked.Shell.LocalPhase
end
