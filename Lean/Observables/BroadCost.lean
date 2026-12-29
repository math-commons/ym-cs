import BroadRange

/-!
# A bounded exponential price per doubling at a fixed thermal time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Broad
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open LimitRank (side)
variable {κ K A D μ : ℝ} {σ : Spectrum F}

def charge (d : ℕ) := log (cost d ^ 2) / log 2

lemma charge_nn (d : ℕ) : 0 ≤ charge d :=
  div_nonneg (log_nonneg (one_le_pow₀ (cost_one d)))
    (log_nonneg (by norm_num))

lemma price (i : 0 < t) (f : (2:ℝ)^n ≤ exp (s*t))
    (e : charge d*s ≤ d*(M-μ)) :
    (cost d^2)^n * allowance d M t ≤ allowance d μ t := by
  have b : 0 < log 2 := log_pos (by norm_num)
  have q := cost_pos d
  have a : (n:ℝ)*log 2 ≤ s*t := by
    rw [← log_pow,← log_exp (s*t)]
    exact log_le_log (by positivity) f
  have h : (n:ℝ)*log (cost d^2) ≤ d*(M-μ)*t := by
    calc
      _ = charge d * (n*log 2) := by unfold charge; field_simp
      _ ≤ charge d * (s*t) := mul_le_mul_of_nonneg_left a (charge_nn _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e i.le
  rw [allowance,allowance,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity),
    ← exp_log (pow_pos (pow_pos q 2) n),log_pow,← exp_add,exp_le_exp]
  linarith only [h]

lemma large (p : 0 < κ) (h : κ ≤ 1) (j : 0 < d) (i : 0 < t)
    (o : 0 ≤ ε) (e : (cost d^2)^n * ε < 1)
    (c : Covers σ d t κ (degree d) ε) :
    Covers σ d t κ (2^n * degree d) ((cost d^2)^n * ε) := by
  induction n with
  | zero => simpa using c
  | succ n ih =>
    have k := cost_pos d
    have l := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_pow₀ (cost_one d) (n:=2)) (Nat.le_succ n)) o
    have u := ih (l.trans_lt e)
    rw [pow_succ' (cost d^2),sq (cost d),mul_assoc,mul_assoc] at e
    rw [pow_succ' (2:ℝ),mul_assoc,pow_succ' (cost d^2),sq (cost d),mul_assoc,mul_assoc]
    rw [sq (cost d)] at u
    exact grow p h (reach_lower d n) j i (by positivity) e u

#print axioms charge_nn
#print axioms price
#print axioms large

end YMCS.Five.Exterior.Broad
