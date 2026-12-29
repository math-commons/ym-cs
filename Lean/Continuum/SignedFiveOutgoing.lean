import SignedFiveCooling
/-! The actual uncut kernel, in outgoing variables, with the original signed normalization. -/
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

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}

variable {J : Field (Cells.fine l M) → ℂ} {u : ℝ}

def outgoing (β : ℝ) (k : ℤ) (s : ℝ) (f : Comparison.Test M)
    (J : Field (Cells.fine l M) → ℂ) :=
  (∫ V, f.w V • (Cut.whole l M).applyK s (fun U => density β k U * J U) V ∂prior M) /
    Z (Cells.fine l M) β k

lemma adjoint_price (β : ℝ) (k : ℤ) (p : 0 ≤ s) (f : Comparison.Test M)
    (b : Measurable J) (y : ∀ U, ‖J U‖ ≤ 1) :
    outgoing β k s f J = Torus.expectation β k (fun U => J U * ((pulled l p f).w U:ℂ)) := by
  rw [outgoing,Comparison.Test.adjoint _ _ p (integ β k b y),Torus.expectation]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [Complex.real_smul,pulled]
  ring

lemma Strong.outgoing_bound (q : Strong (Cells.fine l M) β k (spanFine l) (portion l*t) u)
    (p : 0 ≤ s) (h : Facial x f) (e : Forces x t f)
    (b : 0 ≤ t) (a : noiseCost M s (portion l*t) ≤ u)
    (z : Measurable J) (y : ∀ U, ‖J U‖ ≤ 1)
    (j : Box (spanFine l) (fun U => J (slide (root l x) U))) :
    ‖outgoing β k s f J‖ ≤ 3*u := by
  rw [adjoint_price β k p f z y,translated (F:=fun U => J U * ((pulled l p f).w U:ℂ)) β k
    (z.mul (Complex.continuous_ofReal.measurable.comp (pulled l p f).meas)) (root l x)]
  exact q.forward p h e b a j

end YMCS.Marked.Shell.LocalPhase
end
