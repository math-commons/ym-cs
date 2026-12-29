import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Fixed-radius substitution and the induction on actual additions

A row norm here includes the output weights at its own base. The original
diameter in input units and the saved distance to a specified high slot
are treated separately. The interval hypothesis is used once per age.
-/

namespace YMCS.Anchored

open Finset Real

variable {ι R : Type*} [NormedCommRing R] [NormOneClass R]
  {ρ q δ : ℝ}

theorem product_bound (f : ι → R) (s : Finset ι) (hf : ∀ i ∈ s, ‖f i‖ ≤ ρ) :
    ‖∏ i ∈ s, f i‖ ≤ ρ^s.card :=
  (Finset.norm_prod_le _ _).trans
    ((prod_le_prod (fun _ _ => norm_nonneg _) hf).trans_eq (prod_const _))

/-- A single difference even for monomials with arbitrarily many
occurrences of the same variable. The indices refer to slots. -/
theorem product_change {f g : ι → R} {s : Finset ι}
    (hp : 0 < ρ) (hq : 0 ≤ q) (room : q < 1) (hd : 0 ≤ δ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ q*ρ) (hg : ∀ i ∈ s, ‖g i‖ ≤ ρ)
    (diff : ∀ i ∈ s, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ δ/(ρ*(1-q))*ρ^s.card := by
  classical
  have hr := sub_pos.mpr room
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,sub_self,norm_zero]
    positivity
  | @insert a s ha ih =>
    have inside := subset_insert a s
    have old := ih (fun i h => hf i (inside h)) (fun i h => hg i (inside h))
      (fun i h => diff i (inside h))
    have g0 := product_bound g s (fun i h => hg i (inside h))
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha]
    have first := mul_le_mul (hf a (mem_insert_self ..)) old (norm_nonneg _)
      (by positivity)
    have second := mul_le_mul (diff a (mem_insert_self ..)) g0 (norm_nonneg _) hd
    calc
      _ = ‖f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)
             + (f a - g a) * ∏ i ∈ s, g i‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans first) ((norm_mul_le _ _).trans second))
      _ = _ := by rw [pow_succ]; field_simp; ring

/-- Drop the slot labels only after spending the spare exponential.
The sum may be over any finite set of terms touching the given site. -/
theorem root {α : Type*} (S : Finset α) (D d v : α → ℝ) (μ R : ℝ)
    (hm : 0 ≤ μ) (nn : ∀ i ∈ S, 0 ≤ v i)
    (keep : ∀ i ∈ S, d i ≤ D i) (hit : ∀ i ∈ S, R ≤ D i) :
    ∑ i ∈ S, v i * exp (2*μ*d i) ≤ exp (-μ*R) * ∑ i ∈ S, v i * exp (3*μ*D i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (nn i hi)
  exact exp_le_exp.mpr (by nlinarith [keep i hi,hit i hi])

/-- The incoming anchor and all the marks can use their original
diameter. The dilation pays for the stronger output weights. -/
theorem anchor {D m μ γ l : ℝ} (hd : 0 ≤ D)
    (hg : 0 ≤ γ) (hm : m ≤ D) (room : γ ≤ μ-3*μ/l) :
    exp (3*μ*(D/l)) * exp (γ*m) ≤ exp (μ*D) := by
  rw [← exp_add]
  apply exp_le_exp.mpr
  rw [show 3*μ*(D/l) = (3*μ/l)*D by ring]
  nlinarith

/-- A bound with the transport constant T taken once. Age k may
stand for a variable sequence of dilations with inverse product
bounded by q^k. -/
theorem all_ages {K A T : ℝ} (hq : 0 ≤ q) (room : q < 1) (hA : 0 ≤ A)
    (hT : 0 ≤ T) (hk : 0 ≤ K) {u : ℕ → ℝ} {n : ℕ}
    (local_cost : ∀ i < n, u i ≤ A) :
    T * (q^n*K + ∑ i ∈ range n, q^i * u i) ≤ T * (K + A*(1-q)⁻¹) := by
  have hg := hasSum_geometric_of_lt_one hq room
  have h := (hg.summable.sum_le_tsum (range n) (fun i _ => pow_nonneg hq i)).trans_eq
    hg.tsum_eq
  apply mul_le_mul_of_nonneg_left _ hT
  apply add_le_add
  · exact mul_le_of_le_one_left hk (pow_le_one₀ hq room.le)
  calc
    _ ≤ ∑ i ∈ range n, q^i * A :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (local_cost i (mem_range.mp hi))
        (pow_nonneg hq i))
    _ = A * ∑ i ∈ range n, q^i := by rw [← sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left h hA

/-- The new fluctuating term need only obey its bound on histories
which have already stayed in the admissible ball. This hypothesis is
conditional at every step and is discharged by strong induction. -/
theorem uniform {K K₀ C T : ℝ} (hq : 0 ≤ q) (room : q < 1) (hC : 0 ≤ C)
    (hT : 0 ≤ T) (h0 : 0 ≤ K₀) (start : K₀ ≤ K)
    (budget : T*(K₀ + (C+1)*(1-q)⁻¹) ≤ K)
    {x u : ℕ → ℝ} {J : ℕ} (initial : x 0 ≤ K₀)
    (single : ∀ i < J, x i ≤ K → u i ≤ 1)
    (interval : ∀ n ≤ J, 0 < n →
      x n ≤ T * (q^n * K₀ + ∑ i ∈ range n, q^i * (C + u (n-1-i)))) :
    ∀ n ≤ J, x n ≤ K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hj
    by_cases zero : n = 0
    · exact zero ▸ initial.trans start
    refine (interval n hj (by omega)).trans (le_trans ?_ budget)
    apply all_ages hq room (by positivity) hT h0 (u := fun i => C + u (n-1-i))
    intro i hi
    exact add_le_add_right (single (n-1-i) (by omega) (ih _ (by omega) (by omega))) C

end YMCS.Anchored
