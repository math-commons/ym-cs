import GibbsAdjacent
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}



omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Tame.row_plain (t : Tame A b R P H) (hb : 0 ≤ b) (i : I) :
    ∑ j, H i j ≤ 1/1024 :=
  (sum_le_sum (s := univ) fun j _ => le_mul_of_one_le_left (t.pos i j)
    (one_le_exp (mul_nonneg hb (A.pos i j)))).trans (t.row i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Tame.unweighted (t : Tame A b R P H) (hb : 0 ≤ b) :
    Tame (plain I) 0 R P H :=
  ⟨t.cont,t.pos,by simpa using t.row_plain hb,t.mixed,t.bend,t.slope⟩

omit [Fintype I] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Lip.shrink {s : ℝ} (t : Lip R h a) (u : s ≤ R) : Lip s h a :=
  fun _ e i _ w => t _ (grow e u) i _ (closedBall_subset_closedBall u w)

theorem Tame.adjacent (t : Tame (plain I) 0 R P H)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    {s : ℝ} (p : 0 < s) (q : R/2 ≤ s) (u : s ≤ R) (o : I)
    (d : Continuous h) (y : ∀ i, 0 ≤ a i) (l : Lip R h a) :
    movement μ s R P h ≤ 2048/R*∑ i, a i := by
  have r := p.trans_le u
  haveI : Nonempty I := ⟨o⟩
  have b : 0 ≤ (0:ℝ) := le_rfl
  let W := (plain I).cell o b
  have k : Admissible W R (movement μ s R P) (4*(512/R)*exp (-(0*0/2))) := by
    refine close (move_initial μ p u t.cont W) (by positivity : 0 ≤ 512/R) ?_
    intro L w f e v z m
    refine ⟨fun i => 512/R*v i,?_,fun _ _ => le_rfl,?_⟩
    · intro i hi
      simp [W,Cover.cell,plain] at hi
    intro i
    have j := (w.2 _ (K_cont μ r t.cont e i) _ (shift_nn t.pos z i)
      (t.update_lip μ dim r e z m i)).trans
        (mul_le_mul_of_nonneg_left (t.charge o b z i) w.1)
    unfold movement at j
    rw [stationary μ r t.cont e i] at j
    exact (abs_sub_le _ _ _).trans (add_le_add (t.site_move μ dim p q u e z m i) j)
  have v := k.2 h d a y l
  simpa [cost,W,Cover.cell,← mul_div_assoc,show (4:ℝ)*512 = 2048 by norm_num] using v

end YMCS.Gibbs
end
