import SignedFiveShieldStep
/-! One polynomial price covers the fixed marks and every exceptional site. -/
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
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

def bufferFee (w n j : ℕ) := w*(n+1)+(j+2)

lemma buffer_bound (a : q.a ≤ 1/4) (v : 1 ≤ d) (w n j : ℕ) :
    4*surcharge q w (n+d) ≤ surcharge q (bufferFee w n j) d * q.a^(j+1) := by
  have g : q.a ≤ 1 := by linarith
  have u : 4 ≤ q.a⁻¹ := by rw [le_inv_comm₀ (by norm_num) q.pos]; simpa [one_div] using a
  apply (mul_le_mul_of_nonneg_right u (charge_pos _ _ _).le).trans
  have h : 4*w*(n+d)+(1+(j+1)) ≤ 4*bufferFee w n j*d := by
    have f : n+d ≤ (n+1)*d := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right n v) _
    have y := Nat.le_mul_of_pos_right (4*(j+2)) v
    unfold bufferFee
    nlinarith [Nat.mul_le_mul_left (4*w) f]
  have e := pow_le_pow_of_le_one q.pos.le g h
  rw [pow_add,pow_add _ 1,pow_one] at e
  rw [surcharge,surcharge,← mul_inv_rev,inv_mul_eq_div, inv_eq_one_div,
    div_le_div_iff₀ (mul_pos (pow_pos q.pos _) q.pos) (pow_pos q.pos _),one_mul]
  exact e.trans_eq (by ring)

end YMCS.Marked.Shell.LocalPhase
end
