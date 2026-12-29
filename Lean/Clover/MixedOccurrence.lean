import MixedRatio
/-!
# Absolute occurrence coefficients with a fixed cutoff
-/
set_option autoImplicit false
namespace YMCS.Mixed
open Vertices Finset MeasureTheory CountableRows LogSeries AbsoluteSeries Evaluation Occurrence
noncomputable section
section
variable {M : Type*} [AddCommMonoid M]
variable [Countable M] {ι α E : Type*}
  [LinearOrder ι] [Fintype ι] [Countable α]
  [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  (V : Input ι α E (A M)) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Countable M] [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem ordinary (row : Row V P) (v : Value M) (B : Finset ι)
    (h : IsUnit (high V P μ B)) :
    Evaluation.test v (high V P μ B) = observed V P μ v B ∧ observed V P μ v B ≠ 0 := by
  have hu : Evaluation.test v (high V P μ B) ≠ 0 := (h.map (evaluate v)).ne_zero
  have eq : Evaluation.test v (high V P μ B) = observed V P μ v B := by
    unfold high observed at *
    rw [Evaluation.integral _ _ h]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun X => ?_
    have sn : Summable (fun a => if V.S a ⊆ B then V.term P X a else 0) :=
      by
        apply ((terms V P (fixed V P row) X).indicator {a | V.S a ⊆ B}).congr
        intro a
        simp [Set.indicator]
    dsimp only
    rw [(Evaluation.test v).map_tsum sn]
    congr 1
    apply tsum_congr
    intro a
    split
    · rfl
    · exact map_zero _
  exact ⟨eq,eq ▸ hu⟩

theorem rooted (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) {B : Finset ι} {x : ι} (hx : x ∈ B) :
    let L := logAt V P μ B x
    Summable (fun m => ‖entry m L‖) ∧
      (∑' m, ‖entry m L‖) ≤ (P.t/P.u)^2 ∧
    ∀ v : Value M, observed V P μ v B ≠ 0 ∧ observed V P μ v (B.erase x) ≠ 0 ∧
      HasSum (fun m => v.atM m * entry m L)
        (Complex.log (observed V P μ v B / observed V P μ v (B.erase x))) := by
  obtain ⟨i,j,c,b⟩ := Mixed.ratio V P μ dim row hx
  have sel := AbsoluteSeries.absolute (logAt V P μ B x)
  refine ⟨sel.1,sel.2.trans (ArrayLog.absolute c b),?_⟩
  intro v
  obtain ⟨e,n⟩ := ordinary V P μ row v B i
  obtain ⟨f,m⟩ := ordinary V P μ row v _ j
  have up := P.tp.trans slack
  have d : (P.t/P.u)^2 < 1 := pow_lt_one₀
    (div_nonneg P.tp.le up.le) ((div_lt_one up).mpr slack) (by decide)
  refine ⟨n,m,?_⟩
  rw [← e,← f,← recover v _ _ j c ((distance c b).trans_lt d)]
  exact (converges v _).hasSum

end
variable {α : Type*}
variable {ι E : Type*} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
  [MeasurableSpace E] (V : Input ι α E ℂ) (P : Parameters)

omit [Fintype ι] in
theorem retain (row : Row V P) : Row (label V) P := by
  intro F i
  simpa only [fee,Input.charge,label,norm_atom] using row F i

variable [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem coefficients (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) {B : Finset ι} {x : ι} (hx : x ∈ B) :
    let c := coeff V P μ B x
    Summable (fun m => ‖c m‖) ∧ (∑' m, ‖c m‖) ≤ (P.t/P.u)^2 ∧
    ∀ u : α → ℂ, (∀ a, ‖u a‖ ≤ 1) →
      actual V P μ B u ≠ 0 ∧ actual V P μ (B.erase x) u ≠ 0 ∧
      HasSum (fun m => power u m * c m)
        (Complex.log (actual V P μ B u / actual V P μ (B.erase x) u)) := by
  obtain ⟨s,b,h⟩ := rooted (label V) P μ dim (retain V P row) slack hx
  refine ⟨s,b,?_⟩
  intro u hu
  have eval (D : Finset ι) :
      observed (label V) P μ (character u hu) D = actual V P μ D u := by
    simp only [observed,term,actual]
    rfl
  have get := h (character u hu)
  rw [eval,eval] at get
  exact get

#print axioms rooted
#print axioms coefficients
end
end YMCS.Mixed
