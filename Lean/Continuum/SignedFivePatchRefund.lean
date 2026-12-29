import SignedFivePatchPay
/-! The price per unmarked site is independent of the power requested at the alarm sites. -/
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


open Torus.Bridge
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {R E : Finset ι}

def surcharge (q : Mesh 1) (w m : ℕ) := (q.a^(4*w*m))⁻¹

lemma charge_pos (q : Mesh 1) (w m : ℕ) : 0 < surcharge q w m :=
  inv_pos.mpr (pow_pos q.pos _)

lemma charge_mono (h : q.a ≤ 1) (v : n ≤ m) :
    surcharge q w n ≤ surcharge q w m := by
  unfold surcharge
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos q.pos _)
    (pow_le_pow_of_le_one q.pos.le h (Nat.mul_le_mul_left _ v))

lemma patch_refund [DecidableEq ι] (a : q.a ≤ 1) (s : S ⊆ R) (v : 0 < w) (j : ℕ) :
    (q.a^j)^(w*R.card) ≤
      ((q.a^(j+1+1+2))^w)^(R \ S).card * (surcharge q w (R \ S).card * (q.a^j)^S.card) := by
  rw [mul_left_comm,surcharge,le_inv_mul_iff₀ (pow_pos q.pos _)]
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_of_le_one q.pos.le a
  have l₀ := card_sdiff_add_card_eq_card s
  have g : j*S.card ≤ j*(w*S.card) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ v)
  rw [← l₀]
  linarith

end YMCS.Marked.Shell.LocalPhase
end
