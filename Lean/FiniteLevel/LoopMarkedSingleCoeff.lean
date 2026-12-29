import LoopMarkedCover

/-!
# Local price of a rooted coefficient from its own moments
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

variable (n : ℕ) (d : α → ℝ) (hd : ∀ a, 0 < d a) (bd : ∀ a, ‖V.coeff a‖ ≤ d a)
    (hn : 0 < n)

variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    {B : Finset ι} {x : ι} (hx : x ∈ B)

include hd bd hn dim row

omit [Countable α] in
lemma high_small (h : highOrder V m = n) (B : Finset ι)
    (live : IsUnit (high (label V) P μ B)) :
    bucket m (prices V P n d) (high (label V) P μ B - 1) ≤ 1/16 := by
  letI := Conditioned.prob μ (cap_pos P)
  let ν := Conditioned.product (ι:=ι) μ (P.δ/P.t)
  letI : IsProbabilityMeasure ν := by unfold ν Conditioned.product; infer_instance
  have e : high (label V) P μ B = ∫ X, NormedSpace.exp (raw V P B X) ∂ν := by
    unfold high ν
    apply integral_congr_ae
    filter_upwards with X
    congr 1
    apply tsum_congr
    intro a
    simp only [part,label]
  rw [e] at live ⊢
  have hi : Integrable (fun X => NormedSpace.exp (raw V P B X)) ν := by
    by_contra bad
    have g := (live.map (Evaluation.evaluate (character (0 : α → ℂ) (by intro; simp)))).ne_zero
    rw [integral_undef bad,map_zero] at g
    exact g rfl
  have m₀ := cover_bound V P m μ dim row hn h
  exact exp_average (F:=raw V P B) (μ:=ν) m _ (fun i => (prices_pos V P n d hd hn i).le)
    (raw_constant V P row B) ((tally_le V m).trans_eq h) hi
    (covers_cost V P m n d hd bd hn row h B) m₀.1 m₀.2

include hx in
theorem single_coeff (h : highOrder V m = n) :
    amount (prices V P n d) m * ‖Occurrence.coeff V P μ B x m‖ ≤ 1 := by
  obtain ⟨i,j,k,_⟩ := CountableRows.ratio (label V) P μ dim (Occurrence.retain V P row) hx
  have q (a : α) := (prices_pos V P n d hd hn a).le
  have f := high_small V P m n d hd bd hn μ dim row h
  have g := ratio_bucket m _ q _ _ j (f _ i) (f _ j)
  exact (bucket_select m _ q _).trans (bucket_log m _ q _ k g)

#print axioms high_small
#print axioms single_coeff
end YMCS.Torus.WilsonLoop.Marked.High
