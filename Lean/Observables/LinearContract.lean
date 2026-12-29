import LinearPotential

/-!
# Summing the quadratic term under any fixed strict contraction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Metric Real
open scoped Topology Classical
namespace YMCS.Ward.Curvature
open YMCS.SpatialCost YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.RowSubstitution
open YMCS.Ward
variable {Y J X Z : Type} [PseudoMetricSpace Y] [Finite Y] [PseudoMetricSpace Z] [Finite Z]
variable {p : J → Y} {b : X → Z} {x : Z} {f : Z → Y} {r μ : ℝ} {hr : 0 ≤ r}
variable {F : Series X} {A g : X → Series J} {K B t : ℝ}

open YMCS.Torus YMCS.Torus.Prediction YMCS.Ward.Path
open YMCS.AnalyticHistory (tail axis color)
variable {M : Shape} {C : ℝ} {hm : 0 < μ}

open YMCS.ClassicalLift
variable {R : Stage J} {ε ρ : ℝ}

variable {l : ℕ+} {N : ℕ} {L : ℕ → Stage J}

variable {D q : ℝ} {W : Weight (J →₀ ℕ)} {E : Series J} {j : ℕ}


def Contract (hm : 0 < μ) (q : ℝ) (N : ℕ) (L : ℕ → Stage J) :=
  Ceiling (L 0) hm 1 ∧ ∀ n < N, ∀ a x j, Gain (L n) hm 1 q
    (localWeight (L (n+1)) hm x) ((L (n+1)).A a x j)

theorem Contract.cost (v : Contract hm q N L) (h : 0 ≤ q) (s : q ≤ 1)
    (n : ℕ) (e : n ≤ N) : Ceiling (L n) hm (q^n) := by
  induction n with
  | zero => rw [pow_zero];exact v.1
  | succ i ih =>
    intro a x j
    have t := (v.2 i e a x j).bound (pow_nonneg h i) (pow_le_one₀ h s)
      (ih (Nat.le_of_succ_le e))
    rw [pow_one,← pow_succ'] at t
    exact t

def factorAt (D q : ℝ) (n : ℕ) := ∏ i ∈ range n, (1+D*q^i)

lemma factor_pos (d : 0 ≤ D) (h : 0 ≤ q) (n : ℕ) : 1 ≤ factorAt D q n :=
  Finset.one_le_prod (fun i _ => le_add_of_nonneg_right (by positivity))

lemma expand_factor (D q : ℝ) (n : ℕ) :
    factorAt D q n = 1+∑ i ∈ range n, D*q^i*factorAt D q i := by
  induction n with
  | zero => simp [factorAt]
  | succ i ih =>
    have e : factorAt D q (i+1) = factorAt D q i*(1+D*q^i) :=
      prod_range_succ _ _
    rw [e,sum_range_succ,← add_assoc,← ih]
    ring

lemma cap_factor (d : 0 ≤ D) (h : 0 ≤ q) (s : q < 1) (n : ℕ) :
    factorAt D q n ≤ exp (D*(1-q)⁻¹) := by
  calc
    _ ≤ ∏ i ∈ range n, exp (D*q^i) := by
      apply Finset.prod_le_prod
      · intro i _;positivity
      · intro i _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = exp (D*(∑ i ∈ range n, q^i)) := by rw [← exp_sum,← mul_sum]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (Frames.geometric h s n) d

theorem PotentialSteps.accumulate (v : PotentialSteps hm l C D N L)
    (c : 0 ≤ C) (d : 0 ≤ D) (h : 0 ≤ q) (s : q ≤ 1)
    (u : ∀ n ≤ N, Ceiling (L n) hm (q^n)) (n : ℕ) (e : n ≤ N) :
    Ceiling (L n) hm (C*factorAt D q n*(L n).b⁻¹) := by
  let P (i : ℕ) := min (q^i) (C*factorAt D q i*(L i).b⁻¹)
  have k (i : ℕ) := zero_lt_one.trans_le (L i).big
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have b (i) (hi : i < n) : 0 ≤ P i ∧ P i ≤ 1 ∧ Ceiling (L i) hm (P i) := by
      have z := k i
      have t := factor_pos d h i
      have a := hi.le.trans e
      exact ⟨by unfold P;positivity,(min_le_left _ _).trans (pow_le_one₀ h s),
        fun x y j => le_min (u i a x y j) (ih i hi a x y j)⟩
    have w (i) (hi : i ∈ range n) :
        D*(L i).b*P i^2 ≤ C*(D*q^i*factorAt D q i) := by
      have t := mem_range.mp hi
      have z := k i
      rw [sq]
      unfold P
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul (min_le_left _ _) (min_le_right _ _) (b _ t).1 (pow_nonneg h i))
        (by positivity : 0 ≤ D*(L i).b)).trans_eq ?_
      field_simp
    have z := k n
    intro a x j
    rw [← div_eq_mul_inv,le_div_iff₀ z,mul_comm]
    refine (v.bound n e P b a x j).trans ((add_le_add le_rfl (sum_le_sum w)).trans_eq ?_)
    rw [← mul_sum,expand_factor D q n,mul_add,mul_one]

theorem PotentialSteps.contract (v : PotentialSteps hm l C D N L)
    (c : 0 ≤ C) (d : 0 ≤ D) (h : 0 ≤ q) (s : q < 1)
    (a : Contract hm q N L) (n : ℕ) (e : n ≤ N) :
    potential (L n) hm (C * exp (D*(1-q)⁻¹)) := by
  have w := a.cost h s.le
  intro i x j
  have m := zero_lt_one.trans_le (L n).big
  exact le_min ((w n e i x j).trans (pow_le_one₀ h s.le))
    ((v.accumulate c d h s.le w n e i x j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cap_factor d h s n) c)
        (by positivity)))

#print axioms Contract.cost
#print axioms factor_pos
#print axioms expand_factor
#print axioms cap_factor
#print axioms PotentialSteps.accumulate
#print axioms PotentialSteps.contract

end YMCS.Ward.Curvature
