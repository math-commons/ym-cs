import TileResidual
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

theorem Controlled.lift {U : Field M} {F : Field (fine k M)} {Q : ℝ}
    (c : Controlled H ε F Q) (z : ErrorAt U F δ) (h : 0 ≤ H)
    (hl : 2 ≤ k.val) (v : 0 ≤ ε) (m : 0 ≤ δ) (small : 32*ε ≤ 1)
    (flatF : flat 1 F) (act : k.val*Q ≤ A) (q : 0 ≤ Q)
    (g : 2*links (mismatch U F) ≤ H^2*A) :
    Controlled H (ε+δ) U A := by
  intro N b B i j
  have w : (2:ℝ) ≤ k.val := by exact_mod_cast hl
  have x := c (B.comp (actual k M)) i j
  rw [Nat.cast_mul] at x
  have d := scale_charge h v (Nat.cast_nonneg b) w act x
  have f : √(energy F) ≤ 30*H*√A := by
    refine (c.out flatF h small).trans ?_
    have a : Q ≤ A := (le_mul_of_one_le_left q (by linarith : (1:ℝ) ≤ k.val)).trans act
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt a) (by positivity)
  have e := ErrorAt.paid B U F z i j h m f g
  have u := curl_paid B (mismatch U F) i j h g
  refine (mul_le_mul_of_nonneg_left (split_bound B U F i j) (sqrt_nonneg _)).trans ?_
  rw [mul_add,mul_add]
  exact (add_le_add (add_le_add d u) e).trans_eq (by unfold charge; ring)

/-- Stationary identity in real fields with a budget for *local*
nonlinear errors. The index ε is a sum of errors in reverse time. -/
inductive LiftChain (k : ℕ+) (τ : ℝ) :
    {M : Shape} → Field M → ℝ → ℝ → Prop where
  | bare {M : Shape} (U : Field M) : LiftChain k τ U (energy U) 0
  | step {M : Shape} {U : Field M} {F : Field (fine k M)}
      {δ ε Q A : ℝ} (old : LiftChain k τ F Q ε)
      (cube : flat 1 F) (err : ErrorAt U F δ) (nn : 0 ≤ δ)
      (identity : A = k.val*Q + links (mismatch U F)/τ) :
      LiftChain k τ U A (ε+δ)

variable {U : Field M}

theorem LiftChain.nn (h : LiftChain k τ U A ε) (p : 0 < τ) : 0 ≤ A ∧ 0 ≤ ε := by
  induction h with
  | bare F => exact ⟨energy_nonneg F,le_rfl⟩
  | step _ _ _ a e ih =>
    rw [e]
    exact ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) ih.1)
      (div_nonneg (links_nn _) p.le),add_nonneg ih.2 a⟩

end
end YMCS.Torus.Squares
