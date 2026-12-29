import SignedFiveLinkCredit
/-! A pointwise integrable majorant for the conditional signed readout. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

open Real Torus.Vacuum.Slice
variable {K : ℝ}

lemma Sound.bill {s : ℝ} (r₀ : Sound k q o (quietPower (patchWidth o) n j) M)
    (a : q.a ≤ 1) (p : 0 ≤ s) (h : ∀ x, Facial x (Y x))
    (t₀ : ∀ x, Forces x (cutLevel o q) (Y x)) (S : Finset (Site M)) (W : Field M)
    (E : Finset (Site (Cells.fine o M))) (u : Site (Cells.fine o M) → Probe)
    (c₀ : E.card ≤ n) (b : ∀ i ∈ E, block (spanFine o) 2 (u i)) :
    ‖fixedRead (beta 1 q.a) k (pass Y S).rest (inserted E u) W‖ ≤
      4*q.a^(j+1)*premium (linkFee q (patchWidth o) n j) s (noiseLevel o q) W := by
  let w := patchWidth o
  let K := linkFee q w n j
  let y := noiseLevel o q
  have g := r₀.conditional h t₀ S W E u b
  have z := q.pos
  have l₀ : 0 ≤ K := (linkFee_pos _ _ _ _).le
  by_cases f : quiet W y
  · refine (g.1 f).trans ?_
    have i := mul_le_mul_of_nonneg_right (charge_mono (w:=w) a c₀)
      (pow_pos z (quietPower w n j + 1)).le
    rw [quiet_credit] at i
    exact i.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) (premium_one l₀ s _ W)))
  refine g.2.trans ?_
  have d : (dirtySet S W y).card ≤ 4*(rough W y).card :=
    (card_le_card inter_subset_right).trans (affected_count W y)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (charge_mono a (Nat.add_le_add_right c₀ _)).trans
    ((link_credit a w n j (not_quiet f) d).trans
      (mul_le_mul_of_nonneg_left (premium_covers p l₀ _ _) (by positivity)))

end YMCS.Marked.Shell.LocalPhase
end
