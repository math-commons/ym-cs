import CloverShellOpJoint
/-! A trace estimate at each polynomial degree with one unbroken empty interval of length d. Each occupied strip is replicated separately. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {s j m d : ℕ}

open Torus.Bridge

lemma heat_nonempty (H : Heat) (h : 0 < H.T.trace.re) : Nonempty H.J := by
  by_contra! t
  simp [Matrix.trace] at h

theorem stack_raw (p : 0 ≤ β) (l j a b : ℕ) (h : 0 < i)
    (x : Stack r) (u : 0 < d) (e : s = x.steps+1+d) :
    ‖rawZ β l j (dim s a b) x.probeAt‖^(2*i) ≤
      x.bill (fun f => ‖rawZ β l j (dim (span r i) a b) (expand r 2 i f)‖) *
        Chart.signedSum β l j (dim (2*i) a b)^x.gaps *
        Chart.signedSum β l j (dim d a b)^(2*i) := by
  obtain ⟨H,V,q,z,y⟩ := joint_exists p l j a b
  have t (m : ℕ) (w : 0 < m) : (H.T^m).trace.re = Chart.signedSum β l j (dim m a b) := by
    rw [z m w,Complex.ofReal_re]
  haveI : Nonempty H.J := heat_nonempty H (by
    have v := t 1 one_pos
    rw [pow_one] at v
    rw [v]
    exact signed_pos p _ _ _)
  have g := op_trace (frame H.positive) (V x.steps x.probeAt) d
  have m := (y _ _ x.inside).1 s (by omega)
  rw [show s-(x.steps+1)=d by omega] at m
  rw [m,t d u] at g
  have c := trace_power (frame H.positive) (2*i)
  rw [t (2*i) (by omega)] at c
  refine (pow_le_pow_left₀ (norm_nonneg _) g (2*i)).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right (factor_power q x _ ?_ c) (pow_nonneg (signed_pos p _ _ _).le _)
  intro f w
  refine (sewn_op _ _).trans ?_
  rw [(y r f w).2 i h]
  exact Complex.re_le_norm _

end Unpaired

end YMCS.Marked.Shell
end
