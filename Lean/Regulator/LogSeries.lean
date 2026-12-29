import Evaluation
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
Absolute occurrence coefficients and evaluation on the unit polydisk
for the deleted log of the actual conditioned integral.
-/

namespace YMCS.LogSeries
open AbsoluteSeries Evaluation Vertices CountableRows NormedSpace MeasureTheory Finset
open scoped Ring
noncomputable section

variable {M : Type*} [AddCommMonoid M]

theorem principal {z : ℂ} (hz : ‖z‖ < 1) :
    ArrayLog.series z = Complex.log (1+z) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_log hz)
  simp only [sum_range_one,pow_zero,Nat.cast_zero,div_zero,sub_zero] at h
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro n
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
    Nat.cast_succ,pow_succ (-1:ℂ) (n+1),pow_succ (-1:ℂ) n]
  ring

theorem distance {x : A M} {s : ℝ}
    (conv : Summable (fun n : ℕ => ‖x^(n+1)‖ / (n+1:ℝ)))
    (bound : ∑' n : ℕ, ‖x^(n+1)‖ / (n+1:ℝ) ≤ s) : ‖x‖ ≤ s := by
  have h := conv.sum_le_tsum {0} (fun _ _ => by positivity)
  exact le_trans (by simpa using h) bound

theorem recover (v : Value M) (I J : A M) (u : IsUnit J)
    (conv : Summable (fun n : ℕ => ‖(I*J⁻¹ʳ-1)^(n+1)‖ / (n+1:ℝ)))
    (small : ‖I*J⁻¹ʳ-1‖ < 1) :
    value v (ArrayLog.series (I*J⁻¹ʳ-1)) =
      Complex.log (test v I / test v J) := by
  have h : ‖test v (I*J⁻¹ʳ-1)‖ < 1 := (contract v _).trans_lt small
  change test v _ = _
  rw [series v conv,principal h,map_sub,multiply,inverse v u,unit_eval,
    add_sub_cancel,div_eq_mul_inv]

variable [Countable M] {ι α E : Type*}
  [LinearOrder ι] [Fintype ι] [Countable α]
  [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  (V : Input ι α E (A M)) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]

def observed (v : Value M) (B : Finset ι) :=
  ∫ X, Complex.exp (∑' a, if V.S a ⊆ B then test v (V.term P X a) else 0)
    ∂Conditioned.product μ (P.δ/P.t)

omit [Countable M] [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem ordinary (row : Row V P) (v : Value M) (B : Finset ι)
    (h : IsUnit (high V P μ B)) :
    test v (high V P μ B) = observed V P μ v B ∧ observed V P μ v B ≠ 0 := by
  have hu : test v (high V P μ B) ≠ 0 := (h.map (evaluate v)).ne_zero
  have eq : test v (high V P μ B) = observed V P μ v B := by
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
    rw [(test v).map_tsum sn]
    congr 1
    apply tsum_congr
    intro a
    split
    · rfl
    · exact map_zero _
  exact ⟨eq,eq ▸ hu⟩

def logAt (B : Finset ι) (x : ι) :=
  ArrayLog.series (high V P μ B * (high V P μ (B.erase x))⁻¹ʳ - 1)

theorem rooted (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) {B : Finset ι} {x : ι} (hx : x ∈ B) :
    let L := logAt V P μ B x
    Summable (fun m => ‖entry m L‖) ∧
      (∑' m, ‖entry m L‖) ≤ (P.t/P.u)^2 ∧
    ∀ v : Value M, observed V P μ v B ≠ 0 ∧ observed V P μ v (B.erase x) ≠ 0 ∧
      HasSum (fun m => v.atM m * entry m L)
        (Complex.log (observed V P μ v B / observed V P μ v (B.erase x))) := by
  obtain ⟨i,j,c,b⟩ := CountableRows.ratio V P μ dim row hx
  have sel := absolute (logAt V P μ B x)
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
end YMCS.LogSeries
