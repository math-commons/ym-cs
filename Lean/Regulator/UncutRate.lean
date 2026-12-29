import UncutInduction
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

/-- Rate for one rejected transition in units of *incoming* coupling. -/
def rejectionRate (l : ℕ+) (γ : ℝ) := 12*γ/l.val

/-- Uniform payment on grids with at most P sites per B^3.
Used only after proving the single-face estimate without any count limit. -/
theorem pay_volume (l : ℕ+) {P : ℝ} (a : 0 < γ) (p : 0 < P) :
    ∀ᶠ B : ℝ in atTop, ∀ M : Shape, count M ≤ P*B^3 →
     exp (-lost M γ B) ≤ exp (-(rejectionRate l γ * (l.val*B))) := by
  filter_upwards [eventually_ge_atTop 1, log_threshold (log P)
    (show 0 < 12*γ by positivity)] with B b u M v
  have h := log_le_log (count_pos M) v
  rw [log_mul p.ne' (by positivity),log_pow] at h
  push_cast at h
  rw [exp_le_exp,neg_le_neg_iff,lost,rejectionRate,← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (l.val:ℝ) ≠ 0)]
  linarith only [h,log_nonneg b,u]

variable {m : ℕ} {P : ℝ}

/-- Inputs for restoring a prefix at fixed physical volume. -/
structure ReturnRange (l : ℕ+) (τ r ρ : ℝ) (k : ℤ) (m : ℕ) (P γ B : ℝ) : Prop where
  large : 1 ≤ B
  round : ∀ n, FaceRound l τ r ρ k m n γ (l.val*B)
  step : LossStep l τ ρ γ B
  pay : ∀ M : Shape, count M ≤ P*B^3 →
    exp (-lost M γ B) ≤ exp (-(rejectionRate l γ * (l.val*B)))

/-- Passage from shape-independent face estimates to the actual
conditional rejection probability with no restriction on the input. -/
theorem ReturnRange.fail (e : ReturnRange l τ r ρ k m P γ B)
    (hl : 2 ≤ l.val) (hr : 0 ≤ r)
    (v : ForwardHistory l τ r ρ k n (l.val*B) W I J)
    (u : Tall m M) (size : count M ≤ P*B^3)
    {Q : Cut l M} (pass : Forward Q r ρ) (p : 0 ≤ s) (eq : s = B/τ) :
    (Q.fail p).rare W I (rejectionRate l γ * (l.val*B)) := by
  obtain ⟨g,w,_⟩ := v.original
  have f := tall_prev hl u
  have h := (e.round n v (fun i => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (f i))).2 f
  apply pass.rare p hr v.process g w h
  rw [eq]
  exact (le_add_of_nonneg_left (exp_pos _).le).trans ((e.step M).trans (e.pay M size))

theorem uniform_return (hl : 32 ≤ l.val) (hr : 0 ≤ r)
    (p : Prices c D) (q : 0 ≤ t) (j : 0 ≤ C) (ht : 0 < τ) (hh : 1 ≤ H)
    (a : 0 < γ) (u : 32*γ ≤ t*r) (e : 32*γ ≤ ρ/(2*τ)) (pp : 0 < P)
    (data : ∀ᶠ B : ℝ in atTop, ∀ n, TwoSamples l τ r ρ k m n B C c t H K) :
    ∀ᶠ B : ℝ in atTop, ReturnRange l τ r ρ k m P γ B := by
  have h₁ : 32 ≤ (l.val:ℝ) := by exact_mod_cast hl
  obtain ⟨B₀,z⟩ := eventually_atTop.1 (all_rounds hl hr p q j ht hh a u e data)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop B₀,
    loss_step h₁ ht a e,pay_volume l a pp] with B b o y x
  exact ⟨b,z _ (o.trans (le_mul_of_one_le_left (zero_le_one.trans b) (by linarith only [h₁]))),y,x⟩

end
end YMCS.Torus.Vacuum.Forest
