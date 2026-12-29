import SheetFiber
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned Conditioning
namespace Sheets

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}
    {m : ℕ}

def repeatMean (m : ℕ) (μ : Measure E) (R : ℝ) (proj : I → J) (P h : (I → E) → ℝ) :=
  avg (product μ R) (lower m proj P) (traceTest proj h)

def discrepancy (m : ℕ) (μ : Measure E) (R : ℝ) (proj : I → J) (P h : (I → E) → ℝ) :=
  |repeatMean m μ R proj P h - avg (product μ R) P h|

omit [DecidableEq J] in
lemma initial (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (c : Continuous P) {δ : ℝ} (W : Cell I J δ) :
    Admissible W R (discrepancy m μ R W.proj P) (2*R) := by
  letI := prob_cube I μ r
  letI := prob_cube J μ r
  refine ⟨by positivity,?_⟩
  intro f d a p l
  have e := (cube (I := I) μ r).diff c d (continuous_const (y := f 0))
    (fun x hx => l.bound p r.le hx W)
  have u := (cube (I := J) μ r).diff (lower_cont m W.proj c) (trace_cont W.proj d)
    (continuous_const (y := f 0)) (fun y hy => l.bound p r.le (pull_in hy W.proj) W)
  rw [(cube μ r).const c] at e
  rw [(cube μ r).const (lower_cont m W.proj c)] at u
  rw [abs_sub_comm] at e
  exact (abs_sub_le _ _ _).trans ((add_le_add u e).trans_eq (by ring))

def penalty (m : ℕ) (μ : Measure E) (R : ℝ) (proj : I → J) (P h : (I → E) → ℝ) (i : I) :=
  |repeatMean m μ R proj P h - repeatMean m μ R proj P (K μ R P h i)|

omit [DecidableEq J] in
lemma penalty_coarse (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (c : Continuous P) (proj : I → J)
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a) (i : I) :
    penalty m μ R proj P h i ≤ 8*R*a i := by
  letI := prob μ r
  letI := prob_cube J μ r
  apply (cube μ r).diff (lower_cont m _ c) (trace_cont _ d) (trace_cont _ (K_cont μ r c d i))
  intro y hy
  let x := pull proj y
  have hx : x ∈ box I R := pull_in hy _
  change |h x - K μ R P h i x| ≤ _
  rw [abs_sub_comm]
  have q := (single μ R).diff (section_cont c i x) (section_cont d i x)
    (continuous_const (y := h x)) (B := 8*R*a i)
  rw [(single μ R).const (section_cont c i x)] at q
  apply q
  intro z hz
  refine (l x hx i z hz).trans ?_
  rw [mul_comm _ (a _)]
  exact mul_le_mul_of_nonneg_left ((diam hz (hx i)).trans (by linarith only [r])) (p i)

end Sheets
end YMCS.Gibbs
end
