import SignedFiveAllBlank
import CloverShellOpActual
/-! Apply the trace estimate to a genuine stack in the signed regulator. -/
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


open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {D : Cut.Frame T} {h : ℝ}

open Torus.Bridge
variable {V : ℕ → Probe → Mat I} {i s d : ℕ}

lemma Reserved.stack (p : Reserved D A h m) (q : Factors V T) (x : Stack r) :
    Reserved D (A * V x.steps x.probeAt)
      (h * x.bill (fun f => ‖V r f‖)) (m + x.gaps) := by
  induction x generalizing A h m with
  | mark f b => exact p.mark _
  | blank d =>
    simp only [Stack.steps,Stack.probeAt,Stack.bill,Stack.gaps,q.empty,mul_one]
    exact p.waiting _
  | glue x y a b =>
    rw [Stack.steps,Stack.probeAt,q.pair x.inside y.inside,Stack.bill,Stack.gaps,
      ← Matrix.mul_assoc,mul_comm (x.bill _),Nat.add_comm x.gaps,← mul_assoc,← Nat.add_assoc]
    exact a (b p)

theorem stack_gaps (q : Factors V T) (g : T.PosSemidef) (x : Stack r) (d : ℕ) :
    ‖(V x.steps x.probeAt * T^d).trace‖ ≤
      x.bill (fun f => ‖V r f‖) * (T^(x.gaps+d)).trace.re := by
  simpa only [Matrix.one_mul,one_mul,zero_add] using
    (((reserve_one (frame g)).stack q x).waiting d).finish

end YMCS.Marked.Shell.LocalPhase
end
