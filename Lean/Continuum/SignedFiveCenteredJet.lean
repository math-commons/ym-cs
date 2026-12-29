import SignedFivePeelMean
/-! Centering at the running signed mean preserves the volume cost per derivative. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

def wordFee (K : ℝ) (h : ℕ) : ℕ → ℝ
  | 0 => K
  | m+1 => wordFee K h m + 2^h*K*wordFee K h m

lemma word_fee_pos (a : 0 ≤ K) (h m : ℕ) : 0 ≤ wordFee K h m := by
  induction m with
  | zero => exact a
  | succ m ih => rw [wordFee]; positivity

theorem centered_jet (a : ∀ y ∈ s, 0 < y) (u : 0 ≤ B) (w : Wide N)
    (v : (Fintype.card (Site N) : ℝ) ≤ D) (l : Census N k s d B)
    (c₀ : Continuous F) (g : LocalWord m F) (y : m + S.card + h ≤ d) :
    BJet s D h (wordFee (derivBill B h) h S.card) (polyWord k x p S F) := by
  have r₀ : 0 ≤ D := le_trans (by positivity) v
  induction S using Finset.induction_on generalizing m F with
  | empty =>
    unfold polyWord
    simp only [prod_empty,mul_one,card_empty,wordFee]
    exact word_jet a u v l g (by simpa using y)
  | @insert i S e ih =>
    rw [card_insert_of_notMem e] at y ⊢
    rw [wordFee,show polyWord k x p (insert i S) F = _ from funext (peel_mean
      (x:=x) (p:=p) i e c₀ k)]
    have z := mean_jet a u w v l (h:=h) (by omega) (x i) (p i)
    exact (ih ((Y_continuous 1 _ _).mul c₀) (g.clover w (x i) (p i)) (by omega)).sub
      (z.mul (ih c₀ g (by omega)) (deriv_pos u h) (word_fee_pos (deriv_pos u h) _ _) r₀)

end YMCS.Marked.Shell.LocalPhase
end
