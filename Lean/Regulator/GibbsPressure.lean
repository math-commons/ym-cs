import GibbsIncrement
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
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}

omit [DecidableEq J] [DecidableEq I] in
lemma split_test (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (proj : I → J) (c : Continuous P) (d : Continuous h) {g : (I → E) → ℝ} (e : Continuous g) :
    discrepancy μ R proj P h ≤ discrepancy μ R proj P (fun x => h x-g x) +
      discrepancy μ R proj P g := by
  letI := prob_cube I μ r
  letI := prob_cube J μ r
  unfold discrepancy repeatMean traceTest
  rw [(cube μ r).sub (lower_cont proj c) (h := fun y => h (pull proj y))
    (g := fun y => g (pull proj y)) (trace_cont _ d) (trace_cont _ e),
    (cube μ r).sub c d e]
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = a-c-(b-d) by intros; ring]
  exact (show ∀ x y : ℝ, |x| ≤ |x-y|+|y| from fun x y => by
    simpa using abs_sub_le x y (0:ℝ)) _ _

theorem Tame.pressure (t : Tame A b R P H) (zero : ∀ i, A.d i i = 0)
    (s : Pairing A.proj) (symm : s.Symmetric R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 0 < R) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    discrepancy μ R A.proj (fun x => u*P x) P ≤
      Fintype.card I*(32*R^2*exp (-(b*N/2))) := by
  let Q := fun x => u*P x
  have v : Tame A b R Q H := t.scale hu
  have y : s.Symmetric R Q := fun x h => congrArg (fun w => u*w) (symm x h)
  have g (B : Finset I) : discrepancy μ R A.proj Q (fun x => P (mask B x)) ≤
      B.card*(32*R^2*exp (-(b*N/2))) := by
    induction B using Finset.induction_on with
    | empty =>
      letI := prob_cube I μ r
      letI := prob_cube J μ r
      have f (x : I → E) : mask ∅ x = 0 := by funext; simp [mask]
      unfold discrepancy repeatMean traceTest
      simp only [f]
      rw [(cube μ r).const (lower_cont _ v.cont),(cube μ r).const v.cont]
      simp
    | @insert i B n ih =>
      have cf (B : Finset I) : Continuous (fun x => P (mask B x)) := t.cont.comp (mask_cont _)
      have a := v.conditioning s y μ dim r i hb cap (h := increment P B i)
        ((cf _).sub (cf _)) (charge_nn t.pos r i) (t.increment_bound r n)
      refine (split_test μ r A.proj v.cont (cf _) (cf B)).trans ((add_le_add
        (a.trans (mul_le_mul_of_nonneg_left (t.charge_root hb r i (zero i))
          (by positivity))) ih).trans_eq ?_)
      rw [card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
      ring
  have a := g univ
  simpa only [all_on,card_univ] using a

end YMCS.Gibbs
end
