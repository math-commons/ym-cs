import LinearAges

/-!
# Uniform curl and first differences with at most one factor of the depth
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


def expense (μ C K : ℝ) := exp (2*(K*Path.price μ C))

lemma expense_big (μ C : ℝ) (k : 0 ≤ K) : 1 ≤ expense μ C K :=
  one_le_exp (mul_nonneg (by norm_num) (mul_nonneg k (price_nonneg ..)))

theorem Cascade.curl (v : Cascade hm l C K ρ N L) (c : 1 ≤ C) (k : 0 ≤ K)
    (hρ : ρ ≠ 0) (hl : 2 ≤ l.val) (n : ℕ) (hn : n ≤ N) :
    ordinary (L n) hm (C * expense μ C K) := by
  intro a x i j
  have w := zero_lt_one.trans_le (L n).big
  refine (v.control c k hρ n hn a x i j).trans ?_
  unfold expense
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bounded hl (mul_nonneg k (price_nonneg μ C)) n)
        (zero_le_one.trans c)) (by positivity)) (by positivity)

def FirstTest (hm : 0 < μ) (C K ρ : ℝ) (L : ℕ → Stage J) (n : ℕ)
    (W : Weight (J →₀ ℕ)) (Q : Series J) :=
  ∃ (G : Series J) (E : ℕ → Series J),
    ((L n).b^3) • Q = G + ∑ i ∈ range n, E i ∧
    cost W G ≤ C ∧
    ∀ i < n, Defect (L i) hm ρ (K * (L i).b) 1 W (E i)

theorem Cascade.difference (v : Cascade hm l C K ρ N L) (c : 1 ≤ C) (k : 0 ≤ K)
    (hρ : ρ ≠ 0) (hl : 2 ≤ l.val) {n : ℕ} (hn : n ≤ N)
    {W : Weight (J →₀ ℕ)} {Q : Series J} (a : FirstTest hm C K ρ L n W Q) :
    (L n).b^3 * cost W Q ≤ C + n * (K*Path.price μ C*expense μ C K) := by
  obtain ⟨G,E,e,b,s⟩ := a
  have d (i) (hi : i ∈ range n) : cost W (E i) ≤ K*Path.price μ C*expense μ C K := by
    have z := mem_range.mp hi
    have h := z.le.trans hn
    have t := zero_lt_one.trans_le (L i).big
    refine (linear_defect (s i z) (zero_le_one.trans c) (expense_big μ C k) hρ
      (v.links i h) (v.curl c k hρ hl i h)).trans_eq ?_
    field_simp
  have m := zero_lt_one.trans_le (L n).big
  have r := (addCost W G (∑ i ∈ range n, E i)).trans
    (add_le_add b ((sumCost _ ..).trans (sum_le_sum d)))
  rw [← e,scaleCost,abs_of_pos (by positivity),sum_const,card_range,nsmul_eq_mul] at r
  exact r

#print axioms expense_big
#print axioms Cascade.curl
#print axioms Cascade.difference

end YMCS.Ward.Curvature
