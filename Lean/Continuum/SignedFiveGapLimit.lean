import SignedFiveGapRaw
import CloverShellOpBalance
/-! Pass the trace estimate to the true determinant at fixed lattice size. -/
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

theorem actual_gaps (p : 0 ≤ β) (k : ℤ) (a b : ℕ) (h : 0 < i)
    (x : Stack r) (u : 0 < d) (e : s = x.steps+1+d) :
    (readout β k (dim s a b) x.probeAt * heatZ β k s a b)^(2*i) ≤
      x.bill (fun f => readout β k (dim (span r i) a b) (expand r 2 i f)) *
        heatZ β k (span r i) a b ^ x.count *
        heatZ β k (x.gaps+d) a b ^ (2*i) := by
  rw [← Stack.scalar]
  have v := x.limit (F:=atTop) (u:=fun j f =>
    ‖rawZ β k.natAbs j (dim (span r i) a b) (expand r 2 i f)‖)
    (v:=fun f => readout β k (dim (span r i) a b) (expand r 2 i f) * heatZ β k (span r i) a b)
    (fun f => raw_norm_limit p k _ _)
  exact le_of_tendsto_of_tendsto' ((raw_norm_limit p k _ _).pow (2*i))
    (v.mul ((signed_limit p k _).pow (2*i)))
    (fun j => raw_gaps p k.natAbs j a b h x u e)


def pooled (β : ℝ) (k : ℤ) (a b s i d : ℕ) (x : Stack r) :=
  (x.count:ℝ) * penalty β k s (span r i) a b +
    ((2*i:ℕ):ℝ) * penalty β k s (x.gaps+d) a b

lemma pooled_volume (i : ℕ) (x : Stack r) (e : s = x.steps+1+d) :
    x.count * span r i + 2*i*(x.gaps+d) = 2*i*s := by
  rw [e,x.length_total,span]
  ring

lemma pooled_bulk (i : ℕ) (x : Stack r) (e : s = x.steps+1+d) (y : ℝ) :
    (x.count:ℝ) * ((span r i:ℝ) / s * y) +
      ((2*i:ℕ):ℝ) * (((x.gaps+d:ℕ):ℝ) / s * y) = ((2*i:ℕ):ℝ) * y := by
  have m := congrArg (fun n : ℕ => (n:ℝ)) (pooled_volume i x e)
  have v : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul (2*i)] at m
  field_simp
  linear_combination y * m

end YMCS.Marked.Shell.LocalPhase
end
