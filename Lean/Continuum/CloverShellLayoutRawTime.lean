import CloverShellLayoutPrice
/-! A finite signed trace comparison at each polynomial approximation, with unchanged transverse sides. -/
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
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {T A : Mat I}
open Torus.Bridge

set_option maxHeartbeats 600000 in
theorem raw_time (p : 0 ≤ β) (l j a b d : ℕ) (h : 0 < i) (t : block r 2 f)
    (e : r+1+2*(2*i) ≤ s) (y : 0 ≤ C)
    (c : entry β l j (dim (span r i) a b) (expand r 2 i f) *
      Real.exp (resizeLog (Chart.signedSum β l j) (2*i) (span r i) a b) ≤ C^(2*i)) :
    ((2*i:ℕ):ℝ) * ‖valueAt β l j (dim s a b) f - valueAt β l j (dim (s+d) a b) f‖ *
      Real.exp (resizeLog (Chart.signedSum β l j) (2*i) (s+d) a b) ≤
      (C + entry β l j (dim s a b) f)*d := by
  obtain ⟨H,V,_,z,u⟩ := joint_exists p l j a b
  haveI : Nonempty H.J := heat_nonempty H (by
    have v := z 1 one_pos
    rw [pow_one] at v
    rw [v,Complex.ofReal_re]
    exact signed_pos p _ _ _)
  let W := Chart.signedSum β l j
  have v (n : ℕ) : 0 < W (dim n a b) := signed_pos p _ _ _
  let ρ := normalizer (2*i) (W (dim (2*i) a b))
  have q : (H.T^(2*i)).trace.re = ρ^(2*i) := by
    rw [z _ (by omega),Complex.ofReal_re,normalizer_pow (by omega) (v _)]
  have cost : ‖V r f‖ / ρ^(r+1) ≤ C := by
    apply scale_norm _ h (v _) y
    rw [(u r f t).2 i h]
    rw [entry,span,scale_eq _ (signed_pos p l j) (by omega)] at c
    exact (div_le_div_of_nonneg_right (Complex.re_le_norm _) (pow_pos (v _) _).le).trans c
  have a₀ : s-(r+1)+(r+1) = s := by omega
  have b₀ : s-(r+1)+d+(r+1) = s+d := by omega
  have g := vary_trace (frame H.positive) (normalizer_pos _ _) (by omega) q
    (by omega : 2*(2*i) ≤ s-(r+1)) (V r f) d (r+1) (v s) (v (s+d))
    (by rw [a₀,z _ (by omega)]) (by rw [b₀,z _ (by omega)])
  have k₀ := (u r f t).1 (s+d) (by omega)
  rw [show s+d-(r+1) = s-(r+1)+d by omega] at k₀
  rw [(u _ _ t).1 s (by omega),k₀,b₀,normalizer_ratio _ _ _ (v _)] at g
  rw [← value_norm p l j (dim s a b) f]
  exact g.trans (mul_le_mul_of_nonneg_right (add_le_add_left cost _) (by positivity))

end Unpaired

end YMCS.Marked.Shell
end
