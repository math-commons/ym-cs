import SignedFiveRestoreScale
/-! Reserving three further powers per uncharged site leaves the requested power at every failure. -/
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

lemma refund [DecidableEq ι] (a : q.a ≤ 1) (s : S ⊆ R) (z : S.Nonempty) (b : (R \ S).card ≤ m)
    (v : 0 < w) (j : ℕ) :
    (q.a^(j+3*m))^(w*R.card) ≤
      ((q.a^((j+3*m)+1+2))^w)^(R \ S).card * (q.a^j)^S.card := by
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_of_le_one q.pos.le a
  have l := card_sdiff_add_card_eq_card s
  rw [← l]
  have d : j*S.card ≤ j*w*S.card :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ v)
  have e : 3*w*(R \ S).card ≤ 3*m*w*S.card := by
    exact (Nat.mul_le_mul_left (3*w) b).trans
      (by rw [show 3*w*m = 3*m*w by ring]; exact Nat.le_mul_of_pos_right _ (card_pos.mpr z))
  linarith only [d,e]

lemma line_full (v : 0 < w) (p : Payable q k (j+1) w S u) (b : Fund k q)
    (y : 0 < S.card) (e : 2*(w*S.card) ≤ lengthT q) (g : Placed q S x)
    (h : FitsRow S (instant x) w (lengthT q-1)) :
    readout (beta 1 q.a) k q.sides (line S x u) ≤ (q.a^j)^(w*S.card) := by
  have a : 2 ≤ lengthT q := q.counts 2
  obtain ⟨d,q₀⟩ := assemble v p (by omega) g h
  exact q₀.signed b (s:=1) one_pos (by omega) (Nat.mul_pos v y) e

end YMCS.Marked.Shell.LocalPhase
end
