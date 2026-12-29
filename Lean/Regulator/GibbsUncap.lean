import GibbsRadii
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}

theorem all_sites (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (c : Continuous P) (b : Lip R P (fun _ => R/32)) {s : ℝ}
    (q : 0 < s) (l : R/2 ≤ s) (u : s ≤ R) :
    |free μ R P - free μ s P| ≤ Fintype.card I*(128/R^2) := by
  let ρ (B : Finset I) (i : I) := if i ∈ B then s else R
  have p (B i) : 0 < ρ B i := by
    unfold ρ
    split
    · exact q
    exact q.trans_le u
  have y (B i) : ρ B i ≤ R := by unfold ρ; split; exact u; exact le_rfl
  let F (B) := log (part (bank μ (ρ B)) P)
  have a (B : Finset I) : |free μ R P-F B| ≤ B.card*(128/R^2) := by
    induction B using Finset.induction_on with
    | empty =>
      have e : ρ ∅ = fun _ => R := by funext; simp [ρ]
      simp [F,e,free,product,bank]
    | @insert i B n ih =>
      have e (j) (h : j ≠ i) : ρ (insert i B) j = ρ B j := by simp [ρ,h]
      have k := bank_compare μ dim c b (p B) (p (insert i B)) (y _) (y _) i e
        (by simp [ρ,n]) (by simpa [ρ] using l)
      refine (abs_sub_le _ (F B) _).trans ((add_le_add ih k).trans_eq ?_)
      rw [card_insert_of_notMem n,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have k := a univ
  have e : ρ univ = fun _ => s := by funext; simp [ρ]
  rw [card_univ] at k
  unfold F at k
  rw [e] at k
  exact k

/-- A summable price over the radii from the cap to an arbitrary
physical cutoff. Only the coordinate slope on intermediate products is used. -/
theorem uncap (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (c : Continuous P) (b : ∀ z, 1 ≤ z → z ≤ R → Lip z P (fun _ => z/32))
    {s : ℝ} (q : 1 ≤ s) (u : s ≤ R) :
    |free μ R P-free μ s P| ≤ Fintype.card I*(128/s^2) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  have e : R ≤ 2^n*s := hn.le.trans (le_mul_of_one_le_right (by positivity) q)
  clear hn
  induction n generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at e
    rw [le_antisymm e u,sub_self,abs_zero]
    positivity
  | succ n ih =>
    have a : 0 < s := zero_lt_one.trans_le q
    rcases le_total R (2*s) with h|h
    · have g := all_sites μ dim c (b R (q.trans u) le_rfl) a (by linarith only [h]) u
      exact g.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ a.le u 2))
        (by positivity))
    have p := ih (s := 2*s) (by linarith only [q]) h (by rwa [pow_succ,mul_assoc] at e)
    have w := all_sites μ dim c (b (2*s) (by linarith only [q]) h)
      a (by linarith) (by linarith)
    refine (abs_sub_le _ _ _).trans ((add_le_add p w).trans ?_)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show 128/(2*s)^2 + 128/(2*s)^2 = 64/s^2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

end YMCS.Gibbs
end
