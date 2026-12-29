import CloverShellLayoutVary
/-! Charge the marked operator norm to the alternating reflected copies of the same insertion. -/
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

lemma scale_norm [Nonempty I] (A : Mat I) (h : 0 < i) (u : 0 < X) (b : 0 ≤ C)
    (p : sewn A i / X^l ≤ C^(2*i)) :
    ‖A‖ / normalizer (2*i) X ^ l ≤ C := by
  apply le_of_pow_le_pow_left₀ (by omega : 2*i ≠ 0) b
  rw [div_pow,← pow_mul,Nat.mul_comm l,pow_mul (normalizer _ _) (2*i) l,normalizer_pow (by omega) u]
  exact (div_le_div_of_nonneg_right (sewn_op A i) (by positivity)).trans p

lemma scale_eq (Z : Shape → ℝ) (p : ∀ N, 0 < Z N) (h : 0 < w)
    (r m b : ℕ) (y : ℝ) :
    y / Z (dim (w*(r+1)) m b) * Real.exp (resizeLog Z w (w*(r+1)) m b) =
      y / Z (dim w m b)^(r+1) := by
  have q : ((w*(r+1):ℕ):ℝ)/(w:ℝ) = ((r+1:ℕ):ℝ) := by
    rw [Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]
  rw [resizeLog,q,Real.exp_sub,Real.exp_log (p _),Real.exp_nat_mul,Real.exp_log (p _),
    ← mul_div_assoc,div_mul_cancel₀ _ (p _).ne']

def valueAt (β : ℝ) (l j : ℕ) (N : Shape) (f : Probe) :=
  rawZ β l j N f / (Chart.signedSum β l j N:ℂ)

lemma value_norm (p : 0 ≤ β) (l j : ℕ) (N : Shape) (f : Probe) :
    ‖valueAt β l j N f‖ = entry β l j N f := by
  rw [valueAt,norm_div,Complex.norm_real,Real.norm_of_nonneg (signed_pos p _ _ _).le,entry]

end Unpaired

end YMCS.Marked.Shell
end
