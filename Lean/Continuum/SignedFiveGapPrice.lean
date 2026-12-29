import SignedFiveGapLimit
/-! Subtract the same reference pressure on the original and both comparison boxes. -/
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

lemma pooled_cancel (p : 0 ≤ β) (k : ℤ) (a b i : ℕ)
    (x : Stack r) (e : s = x.steps+1+d) :
    Real.exp (pooled β k a b s i d x) =
      heatZ β k (span r i) a b ^ x.count * heatZ β k (x.gaps+d) a b ^ (2*i) /
        heatZ β k s a b ^ (2*i) := by
  have t (d : ℕ) : penalty β k s d a b =
      Real.log (heatZ β k d a b) - d / (s:ℝ) * Real.log (heatZ β k s a b) := rfl
  rw [pooled,t,t,mul_sub,mul_sub,sub_add_sub_comm,pooled_bulk i x e,
    Real.exp_sub,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (heat_positive p _ _ _ _),Real.exp_log (heat_positive p _ _ _ _),
    Real.exp_log (heat_positive p _ _ _ _)]

theorem pooled_split (p : 0 ≤ β) (k : ℤ) (a b : ℕ) (h : 0 < i)
    (x : Stack r) (u : 0 < d) (e : s = x.steps+1+d) :
    readout β k (dim s a b) x.probeAt ^ (2*i) ≤
      x.bill (fun f => readout β k (dim (span r i) a b) (expand r 2 i f)) *
        Real.exp (pooled β k a b s i d x) := by
  have t := actual_gaps p k a b h x u e
  rw [mul_pow,mul_assoc] at t
  rw [pooled_cancel p k a b i x e,← mul_div_assoc]
  exact (le_div_iff₀ (pow_pos (heat_positive p _ _ _ _) _)).mpr t

end YMCS.Marked.Shell.LocalPhase
end
