import SignedFiveHeatJet
import SignedFiveHeatedClover
/-! Centering preserves each of the gains from local energy concentration. -/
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

variable {A Z₀ : ℝ} {X : Samples n}

lemma hot_mean (a : ∀ y ∈ s, 0 < y) (p₀ : 0 ≤ A) (u : 0 ≤ B) (w : Wide N)
    (v : (Fintype.card (Site N) : ℝ)*A ≤ D)
    (l : HeatCensus N k s d A B) (j₀ : 1+h ≤ d) (x : Site N) (p : Label) :
    BJet s D h (A * derivBill B h) (fun y => baseMean y k x p) := by
  have b₀ : Heated 1 (baseY x p) := by
    simpa only [mul_one] using Heated.empty.clover w x p
  simpa only [pow_one,baseMean] using heat_jet a p₀ u v l b₀ j₀

theorem hot_center (a : ∀ y ∈ s, 0 < y) (p₀ : 0 ≤ A) (u : 0 ≤ B) (w : Wide N)
    (v : (Fintype.card (Site N) : ℝ)*A ≤ D) (l : HeatCensus N k s d A B)
    (c₀ : Continuous F) (g₀ : Heated m F) (y : m + S.card + h ≤ d) :
    BJet s D h (A^(m+S.card)*wordFee (derivBill B h) h S.card) (polyWord k x p S F) := by
  have r₀ : 0 ≤ D := le_trans (by positivity) v
  induction S using Finset.induction_on generalizing m F with
  | empty =>
    unfold polyWord
    simp only [prod_empty,mul_one,card_empty,wordFee,add_zero]
    exact heat_jet a p₀ u v l g₀ (by simpa using y)
  | @insert i S e ih =>
    rw [card_insert_of_notMem e] at y ⊢
    rw [wordFee,show polyWord k x p (insert i S) F = _ from funext (peel_mean
      (x:=x) (p:=p) i e c₀ k)]
    have z := hot_mean a p₀ u w v l (h:=h) (by omega) (x i) (p i)
    have r₁ := (ih ((Y_continuous 1 _ _).mul c₀) (g₀.clover w (x i) (p i)) (by omega)).sub
      (z.mul (ih c₀ g₀ (by omega)) (mul_nonneg p₀ (deriv_pos u h))
        (mul_nonneg (pow_nonneg p₀ _) (word_fee_pos (deriv_pos u h) _ _)) r₀)
    apply r₁.more r₀
    rw [show m+1+S.card = m+S.card+1 by omega,
      show m+(S.card+1) = m+S.card+1 by omega,pow_succ]
    exact le_of_eq (by ring)

end YMCS.Marked.Shell.LocalPhase
end
