import StripMatrices
/-! The normalized four-strip inequality for countable strip matrices and the full thermal time. All factors of the ground energy cancel. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {d : ℕ} {μ h v B : ℝ} {P : MatrixEntries} {A : ℕ × ℕ → ℝ}

lemma energy_nn (u : HeatList f X) (m : 0 < μ) (i : ℕ) :
    0 ≤ shifted X μ i := by
  rw [shifted]
  split
  next p =>
    unfold ShortTrace.energy
    linarith only [Real.log_le_log p (u.2.1 (Nat.zero_le i))]
  exact (half_pos m).le

lemma prob_shift (u : HeatList f X) (a : 0 < X j) (μ : ℝ) :
    prob X t j = exp (-t*shifted X μ j) / mass (thermal X t) := by
  rw [prob,shifted,if_pos a,mul_sub,exp_sub,heat_term a,heat_term u.top]
  rfl

abbrev entry (P : MatrixEntries) (X : ℕ → ℝ) (μ h L : ℝ) :=
  amplitude P (prob X L) (shifted X μ) h

def pairTerms (P : MatrixEntries) (X : ℕ → ℝ) (μ h L s : ℝ) :=
  term (entry P X μ h L) (shifted X μ) s

def fourthTerms (P : MatrixEntries) (X : ℕ → ℝ) (μ h L s v : ℝ) :=
  four P (prob X L) (shifted X μ) h s v

def discarded (P : MatrixEntries) (X : ℕ → ℝ) (μ h L : ℝ) (d : ℕ) (s : ℝ) :=
  outside (entry P X μ h L) (shifted X μ) d s

lemma discarded_sum (u : HeatList f X) (p : 0 < t)
    (l : Summable (pairTerms P X μ h t s)) (d : ℕ) :
    HasSum (bad (entry P X μ h t) (shifted X μ) d s) (discarded P X μ h t d s) :=
  outside_sum (amp_nn (prob_nn u p)) l d

theorem four_strip (u : HeatList f X) (p : 0 < t)
    (l : Summable (pairTerms P X μ h t s))
    (w : HasSum (fourthTerms P X μ h t s v) B) (d : ℕ) :
    discarded P X μ h t d s ^ 2 ≤ probTail X d t * B :=
  diagonal_cs d (row_series l d) (prob_nn u p) ((summable_nat_add_iff d).mpr
    (prob_one u p).summable) (four_nn (prob_nn u p)) w
    (fun i _ => (square_diag P (prob X t) (shifted X μ) h s v i).le)

theorem four_explicit {S : Spectrum F} (p : 0 < t) (hd : 0 < d)
    (k : Cluster (weights S z t t t) d ε)
    (l : Summable (pairTerms P (S.L t t) μ h t s))
    (w : HasSum (fourthTerms P (S.L t t) μ h t s v) B) :
    discarded P (S.L t t) μ h t d s ^ 2 ≤ 48*ε*B := by
  have u := S.heat _ _ p p
  have b := (four_nn (P := P) (E := shifted (S.L t t) μ) (h := h) (s := s)
    (v := v) (prob_nn u p) (0,0)).trans (le_hasSum w (0,0) (fun i _ => four_nn (prob_nn u p) i))
  exact (four_strip u p l w d).trans (mul_le_mul_of_nonneg_right (q_bound S hd p p p k) b)

end Strip

end Exterior
end YMCS.Five
end
