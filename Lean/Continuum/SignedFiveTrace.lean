import SignedFiveMatrix
import CloverShellOpStackCost
/-! Bound the normalized difference by a sewn matrix and a dimensionless second ratio. -/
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
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

lemma matrix_variation (A T : Mat I) (p : T.PosSemidef) (m D : ℕ) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (s : (T^(2*m)).trace = (x:ℂ)) (t : (T^(2*m+D)).trace = (y:ℂ))
    (u : (T^(2*m+2*D)).trace = (z:ℂ)) :
    ‖(A*T^(m+D)).trace / (y:ℂ) - (A*T^m).trace / (x:ℂ)‖^2 ≤
      sewn A 1 / x * (x*z/y^2 - 1) := by
  have a := trace_sq A (gapMatrix T m D x y)
  rw [gap_sewn _ p,u,t,s,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re] at a
  rw [gapMatrix,mul_sub,mul_smul_comm,mul_smul_comm,trace_sub,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul] at a
  have X : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have Y : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [div_sub_div _ _ Y X,mul_comm _ (x:ℂ),norm_div,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg hx.le,Real.norm_of_nonneg hy.le,div_pow,
    div_le_iff₀ (by positivity)]
  refine a.trans_eq ?_
  field_simp
  ring

def polyRead (β : ℝ) (l j : ℕ) (N : Shape) (f : Probe) :=
  rawZ β l j N f / (Torus.Bridge.Chart.signedSum β l j N : ℂ)

lemma poly_variation (p : 0 ≤ β) (l j a b D : ℕ) {f : Probe} (h : block r 2 f) :
    let W := fun s => Torus.Bridge.Chart.signedSum β l j (dim s a b)
    let t := 2*(r+1)
    ‖polyRead β l j (dim (t+D) a b) f - polyRead β l j (dim t a b) f‖^2 ≤
      (polyRead β l j (dim t a b) (expand r 2 1 f)).re *
      (W t * W (t+2*D) / (W (t+D))^2 - 1) := by
  intro W t
  obtain ⟨H,V,_,tr,q⟩ := joint_exists p l j a b
  obtain ⟨v,w⟩ := q r f h
  have i := matrix_variation (V r f) H.T H.positive (r+1) D (z:=W (t+2*D))
    (show 0 < W t from signed_pos p _ _ _) (show 0 < W (t+D) from signed_pos p _ _ _)
    (tr _ (by omega)) (tr _ (by omega)) (tr _ (by omega))
  have e := v (t+D) (by unfold t; omega)
  have d := v t (by unfold t; omega)
  rw [show t+D-(r+1) = (r+1)+D by unfold t; omega] at e
  rw [show t-(r+1) = r+1 by unfold t; omega] at d
  rw [e,d,w 1 one_pos,show 2*1*(r+1) = t by unfold t; omega] at i
  simp only [polyRead,Complex.div_ofReal_re]
  exact i

end YMCS.Marked.Shell.LocalPhase
end
