import SignedFiveAcceptedLog
/-! All five accepted integrals are taken at one inverse coupling and at the actual signed level. -/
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

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

def fiveAccepted (k : ℤ) (R : Selection) (q : Mesh 1) : Five.Box :=
  fun t x y => acceptedLog k R (Five.enlarge t x y q)

lemma Reliable.five_log (a : Reliable k R) (v : 0 < s) (e : Five.lines t x y) :
    Tendsto (fun q => fiveAccepted k R q t x y - Five.raw 1 k q t x y)
      (Five.base 1 s) (𝓝 0) := by
  have z (r : ℝ) (b : ((Five.factor r).val:ℝ) = r) : 0 < r := by
    rw [← b]
    positivity
  have l := cell_live (mul_pos (z _ e.1) v) (mul_pos (z _ e.2.1) v) (mul_pos (z _ e.2.2) v)
  exact (a.log_zero l).comp (e.follow 1 s)

lemma Reliable.five_delta (a : Reliable k R) (v : 0 < s) :
    Tendsto (fun q => Five.delta (fiveAccepted k R q) - Five.delta (Five.raw 1 k q))
      (Five.base 1 s) (𝓝 0) := by
  have b := a.five_log v Five.pt111
  have c := a.five_log v Five.pt113
  have d := a.five_log v Five.pt133
  have e := a.five_log v Five.pt333
  have f := a.five_log v Five.pt222
  have y₀ := ((((b.add (c.const_mul 3)).add (d.const_mul 3)).add e).div_const 8).sub f
  norm_num at y₀
  refine y₀.congr fun q => ?_
  unfold Five.delta
  ring

lemma Reliable.five_logB (a : Reliable k R) (v : 0 < s) :
    Tendsto (fun q => Five.logB (fiveAccepted k R q) - Five.logB (Five.raw 1 k q))
      (Five.base 1 s) (𝓝 0) := by
  have y₀ := (((a.five_log v Five.pt111).const_mul 3).sub (a.five_log v Five.pt113)).div_const 2
  norm_num at y₀
  refine y₀.congr fun q => ?_
  unfold Five.logB
  ring

end YMCS.Marked.Shell.LocalPhase
end
