import CloverShellBlockGridRatio
import CloverShellBlockGridAdmit
/-! A signed comparison at two cutoffs retaining the difference of conditional kernels and their centered cost. -/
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
variable {N₂ : Shape} {A₂ : Channel N₂ M} {β₂ : ℝ} {T₂ : Field N₂ → ℂ}

def drift (p : Setup l τ k) (J I : Laws M) (f g : Field M → ℂ) (ε : ℝ) :=
  (cost p I (fun U => g U - f U) +
    ε * cost p J (fun U => f U - value p J f)) / ‖reducedZ p I‖

theorem accepted_drift (a : Active p A β J) (b : Active p A₂ β₂ I)
    (q : capture A p.r₀ (density β k) ≠ 0) (s : capture A₂ p.r₀ (density β₂ k) ≠ 0)
    (v : Relative p J I ε) (h : Continuous T) (w : Continuous T₂) :
    ‖accepted A₂ p.r₀ β₂ k T₂ - accepted A p.r₀ β k T‖ ≤
      drift p J I (conditional A β k T) (conditional A₂ β₂ k T₂) ε := by
  rw [← a.value,← b.value]
  exact v.center (a.paid h) (v.admit_paid (a.paid h) (conditional_meas A β k h))
    (b.paid w) (a.nonzero q) (b.nonzero s)
end MarkFlow

end YMCS.Marked.Shell
end
