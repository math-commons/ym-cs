import LinearStage

/-!
# A cost bound for every consecutive interval without smallness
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


def envelope (l : ℕ+) (a : ℝ) (n : ℕ) :=
  ∏ i ∈ range n, (1+a*((l.val:ℝ)^i)⁻¹)

lemma one_envelope (l : ℕ+) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    1 ≤ envelope l a n :=
  Finset.one_le_prod (fun i _ => le_add_of_nonneg_right (by positivity))

lemma expand (l : ℕ+) (a : ℝ) (n : ℕ) :
    envelope l a n = 1+∑ i ∈ range n, a*((l.val:ℝ)^i)⁻¹*envelope l a i := by
  induction n with
  | zero => simp [envelope]
  | succ i ih =>
    have e : envelope l a (i+1) = envelope l a i*(1+a*((l.val:ℝ)^i)⁻¹) :=
      prod_range_succ _ _
    rw [e,sum_range_succ,← add_assoc,← ih]
    ring

theorem bounded (h : 2 ≤ l.val) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    envelope l a n ≤ exp (2*a) := by
  let S : CornerInterval.Scales :=
    ⟨fun i => (l.val:ℝ)^i,fun _ => l.val,pow_zero _,fun _ => by exact_mod_cast h,
      fun i => pow_succ' _ _⟩
  calc
    _ ≤ ∏ i ∈ range n, exp (a*(S.b i)⁻¹) := by
      apply Finset.prod_le_prod
      · intro i _;positivity
      · intro i _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = exp ((∑ i ∈ range n, (S.b i)⁻¹)*a) := by rw [← exp_sum,← mul_sum,mul_comm]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (CornerInterval.total S n) ha)

structure Cascade (hm : 0 < μ) (l : ℕ+) (C K ρ : ℝ) (N : ℕ) (L : ℕ → Stage J) : Prop where
  links : ∀ i ≤ N, potential (L i) hm C
  scale : ∀ i ≤ N, (L i).b = (l.val:ℝ)^i
  split : ∀ n ≤ N, ∀ a x j k, ∃ (G : Series J) (E : ℕ → Series J),
    ((L n).b^2) • curl ((L n).A a) x j k = G + ∑ i ∈ range n, E i ∧
    cost (localWeight (L n) hm x) G ≤ C ∧
    ∀ i < n, Defect (L i) hm ρ K 1 (localWeight (L n) hm x) (E i)

theorem Cascade.control (v : Cascade hm l C K ρ N L) (c : 1 ≤ C) (k : 0 ≤ K) (hρ : ρ ≠ 0)
    (n : ℕ) (hn : n ≤ N) :
    ordinary (L n) hm (C * envelope l (K*Path.price μ C) n) := by
  have q := price_nonneg μ C
  have p := mul_nonneg k q
  have e := zero_le_one.trans c
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a x j m
    obtain ⟨G,E,r,h,step⟩ := v.split n hn a x j m
    let W := localWeight (L n) hm x
    let z := K*Path.price μ C
    have d (i) (hi : i ∈ range n) :
        cost W (E i) ≤ z*((l.val:ℝ)^i)⁻¹*envelope l z i := by
      have u := mem_range.mp hi
      have y := u.le.trans hn
      have b := linear_defect (step i u) e (one_envelope l p i) hρ (v.links i y) (ih i u y)
      rw [v.scale i y] at b
      exact b
    have s : cost W (G + ∑ i ∈ range n, E i) ≤ C*envelope l z n := by
      refine (addCost _ ..).trans ((add_le_add h ((sumCost _ ..).trans (sum_le_sum d))).trans ?_)
      rw [expand l z n,mul_add,mul_one]
      apply add_le_add le_rfl
      refine le_mul_of_one_le_left (sum_nonneg ?_) c
      intro i _
      have b := one_envelope l p i
      unfold z
      positivity
    have b : 0 < (L n).b := zero_lt_one.trans_le (L n).big
    rw [← r,scaleCost,abs_of_nonneg (sq_nonneg _),mul_comm] at s
    rw [mul_assoc,← sq,inv_pow,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr s

#print axioms one_envelope
#print axioms expand
#print axioms bounded
#print axioms Cascade.control

end YMCS.Ward.Curvature
