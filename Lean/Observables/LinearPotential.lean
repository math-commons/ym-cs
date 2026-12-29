import LinearOrderCost

/-!
# A link estimate from a small quadratic coefficient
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


structure PotentialSteps (hm : 0 < μ) (l : ℕ+) (C D : ℝ) (N : ℕ)
    (L : ℕ → Stage J) : Prop where
  scale : ∀ i ≤ N, (L i).b = (l.val:ℝ)^i
  split : ∀ n ≤ N, ∀ a x j, ∃ (G : Series J) (E : ℕ → Series J),
    (L n).b • (L n).A a x j = G + ∑ i ∈ range n, E i ∧
    cost (localWeight (L n) hm x) G ≤ C ∧
    ∀ i < n, Gain (L i) hm 2 (D*(L i).b) (localWeight (L n) hm x) (E i)

lemma PotentialSteps.bound (v : PotentialSteps hm l C D N L) (n : ℕ) (e : n ≤ N)
    (P : ℕ → ℝ) (u : ∀ i < n, 0 ≤ P i ∧ P i ≤ 1 ∧ Ceiling (L i) hm (P i))
    (a : Axis) (x : Site (L n).M) (j : Axis) :
    (L n).b * cost (localWeight (L n) hm x) ((L n).A a x j) ≤
      C + ∑ i ∈ range n, D*(L i).b*P i^2 := by
  obtain ⟨G,E,z,b,r⟩ := v.split n e a x j
  let W := localWeight (L n) hm x
  have t := zero_lt_one.trans_le (L n).big
  have y := (addCost W G (∑ i ∈ range n, E i)).trans
    (add_le_add b ((sumCost W ..).trans (sum_le_sum fun i h =>
      (r i (mem_range.mp h)).bound (u _ (mem_range.mp h)).1 (u _ (mem_range.mp h)).2.1
        (u _ (mem_range.mp h)).2.2)))
  rw [← z,scaleCost,abs_of_pos t] at y
  exact y

lemma inv_total (h : 2 ≤ l.val) (n : ℕ) : (∑ i ∈ range n, ((l.val:ℝ)^i)⁻¹) ≤ 2 := by
  let S : CornerInterval.Scales :=
    ⟨fun i => (l.val:ℝ)^i,fun _ => l.val,pow_zero _,fun _ => by exact_mod_cast h,
      fun i => pow_succ' _ _⟩
  exact CornerInterval.total S n

lemma cap_unit (u : Ceiling R hm 1) (v : Ceiling R hm q) :
    Ceiling R hm (min 1 q) := fun a x j => le_min (u a x j) (v a x j)

theorem PotentialSteps.small (v : PotentialSteps hm l C D N L) (hl : 2 ≤ l.val)
    (c : 0 ≤ C) (d : 0 ≤ D) (s : 8*D*C ≤ 1)
    (u : ∀ n ≤ N, Ceiling (L n) hm 1) (n : ℕ) (e : n ≤ N) :
    potential (L n) hm (2*C) := by
  let P (i : ℕ) := min 1 (2*C*(L i).b⁻¹)
  have k (i : ℕ) := zero_lt_one.trans_le (L i).big
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have b (i) (hi : i < n) : 0 ≤ P i ∧ P i ≤ 1 ∧ Ceiling (L i) hm (P i) := by
      have z := k i
      exact ⟨by unfold P;positivity,min_le_left ..,ih i hi (hi.le.trans e)⟩
    have w (i) (hi : i ∈ range n) :
        D*(L i).b*P i^2 ≤ D*(2*C)^2*((l.val:ℝ)^i)⁻¹ := by
      have t := mem_range.mp hi
      have z := k i
      refine (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (b i t).1 (min_le_right ..) 2) (by positivity : 0 ≤ D*(L i).b)).trans_eq ?_
      rw [← v.scale i (t.le.trans e)]
      field_simp
    have z := k n
    intro a x j
    refine le_min (u n e a x j) ?_
    rw [← div_eq_mul_inv,le_div_iff₀ z,mul_comm]
    refine (v.bound n e P b a x j).trans ((add_le_add le_rfl (sum_le_sum w)).trans ?_)
    rw [← mul_sum]
    have m := mul_le_mul_of_nonneg_left (inv_total hl n) (by positivity : 0 ≤ D*(2*C)^2)
    linarith only [m,mul_le_mul_of_nonneg_right s c]

#print axioms PotentialSteps.bound
#print axioms inv_total
#print axioms cap_unit
#print axioms PotentialSteps.small

end YMCS.Ward.Curvature
