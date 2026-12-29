import CellScanPriced
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

variable {m : ℕ}

variable {α δ : ℝ} {ht : 0 < τ}

theorem FaceEstimate.multi (t : FaceEstimate l ht k m α A) (hl : 2 ≤ l.val)
    (u : 0 < α) (w : 0 ≤ A) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ B : ℝ, b ≤ B → ∀ p : 0 ≤ B, ∀ δ : ℝ, 0 ≤ δ →
      ∀ n : ℕ, ∀ M : Shape, Tall m M → ∀ f : Test M,
        scan l ht k A α δ n M B p f ≤
          both (2*risk M δ B) + chancesOf (canonical l ht k n M B p) f := by
  obtain ⟨b,h,t⟩ := t
  refine ⟨b,h,?_⟩
  intro B v p δ d n
  induction n generalizing B with
  | zero =>
    intro M a f
    obtain ⟨q,g,e⟩ := t B v p 0 M a
    have r : 0 ≤ risk M δ B := by unfold risk; have := count_pos M; positivity
    rw [scan]
    exact (one_risk q g (h.trans v) u d w f e).trans (settle _ r)
  | succ n ih =>
    intro M a f
    have r : b ≤ l.val*B :=
      v.trans (le_mul_of_one_le_left p (by exact_mod_cast l.pos))
    have z : Tall m (fine l M) := fun i => (a i).trans (Nat.le_mul_of_pos_left _ l.pos)
    obtain ⟨q,g,e⟩ := t B v p (n+1) M a
    rw [scan]
    refine (ih _ r _ _ z _).trans ?_
    rw [back_chances]
    exact (add_le_add le_rfl (one_risk q g (h.trans v) u d w f e)).trans
      (carry _ (risk_step (zero_lt_one.trans_le (h.trans v)) hl M δ))
end
end YMCS.Torus.Vacuum.Forest
