import SheetCost
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

lemma Recipe.compare (u : ValidAt r.setup r.γ r.D r.D' (r.prices R) r.V r.d R σ F)
    (e : 2*exp (-(r.d/8*F)) ≤ 1/2) (x : WindowSize R r.V F M)
    (y : WindowSize R r.V F (twiceTime M)) (n : ℕ) :
    r.anchor R F M n ≠ 0 ∧ r.anchor R F (twiceTime M) n ≠ 0 ∧
      |r.readout R F M n - actualBill l k F M n| ≤ sheetError r.d σ r.V F := by
  obtain ⟨b,j⟩ := restored_log (u.restored x n).1 e
  obtain ⟨c,o⟩ := restored_log (u.restored y n).1 e
  have v := u.pair_price r.charges.2.2.1 y x n
  rw [twice_count,mul_div_cancel_right₀ _ (Vacuum.Forest.count_pos M).ne'] at v
  have w := mul_le_mul_of_nonneg_right y.2 (show 0 ≤ 2*exp (-(σ*F)) by positivity)
  rw [twice_count] at w
  exact ⟨b,c,sheet_algebra (v.trans w) j o⟩

lemma Recipe.accurate (r : Recipe l τ k) (p : 0 < R) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ F in atTop, ∀ M : Shape, WindowSize R r.V F M →
      WindowSize R r.V F (twiceTime M) → ∀ n,
        r.anchor R F M n ≠ 0 ∧ r.anchor R F (twiceTime M) n ≠ 0 ∧
        |r.readout R F M n - actualBill l k F M n| ≤ sheetError r.d σ r.V F := by
  obtain ⟨σ,q,b⟩ := r.charges.2.2.2 R p
  refine ⟨σ,q,?_⟩
  filter_upwards [b,sheet_small r.charges.2.1] with F u z
  exact fun _ x y n => Recipe.compare u z x y n

end
end YMCS.Torus.ObservationGrid
