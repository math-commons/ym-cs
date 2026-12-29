import GibbsDiagonal
import GibbsEnvelope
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

def repeatMean (μ : Measure E) (R : ℝ) (proj : I → J) (P h : (I → E) → ℝ) :=
  avg (product μ R) (lower proj P) (traceTest proj h)

def discrepancy (μ : Measure E) (R : ℝ) (proj : I → J) (P h : (I → E) → ℝ) :=
  |repeatMean μ R proj P h - avg (product μ R) P h|

omit [DecidableEq J] in
lemma initial (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (c : Continuous P) {δ : ℝ} (W : Cell I J δ) :
    Admissible W R (discrepancy μ R W.proj P) (2*R) := by
  letI := prob_cube I μ r
  letI := prob_cube J μ r
  refine ⟨by positivity,?_⟩
  intro f d a p l
  have e := (cube (I := I) μ r).diff c d (continuous_const (y := f 0))
    (fun x hx => l.bound p r.le hx W)
  have u := (cube (I := J) μ r).diff (lower_cont W.proj c) (trace_cont W.proj d)
    (continuous_const (y := f 0)) (fun y hy => l.bound p r.le (pull_in hy W.proj) W)
  rw [(cube μ r).const c] at e
  rw [(cube μ r).const (lower_cont W.proj c)] at u
  rw [abs_sub_comm] at e
  exact (abs_sub_le _ _ _).trans ((add_le_add u e).trans_eq (by ring))

def penalty (μ : Measure E) (R : ℝ) (proj : I → J) (P h : (I → E) → ℝ) (i : I) :=
  |repeatMean μ R proj P h - repeatMean μ R proj P (K μ R P h i)|

omit [DecidableEq J] in
lemma penalty_coarse (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (c : Continuous P) (proj : I → J)
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a) (i : I) :
    penalty μ R proj P h i ≤ 8*R*a i := by
  letI := prob μ r
  letI := prob_cube J μ r
  apply (cube μ r).diff (lower_cont _ c) (trace_cont _ d) (trace_cont _ (K_cont μ r c d i))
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

theorem Tame.penalty_fine (t : Tame A b R P H)
    (s : Pairing A.proj) (symm : s.Symmetric R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (o : I) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a)
    (i : I) (n : (A.cell o hb).near i) :
    penalty μ R A.proj P h i ≤
      8*R*(exp (-(b*N/2))*a i + other (A.cell o hb) a i) := by
  letI := prob_cube J μ r
  have f := lower_cont A.proj t.cont
  have g := trace_cont A.proj d
  unfold penalty repeatMean
  rw [← stationary μ r f g (A.proj i)]
  apply (cube μ r).diff f (K_cont μ r f g _) (trace_cont _ (K_cont μ r t.cont d _))
  intro y hy
  refine (t.diagonal s symm μ r hb cap d p l i hy).trans ?_
  have u : siblings (A.cell o hb) i (s.swap i) := ⟨n,(s.same i).symm,Ne.symm (s.other i)⟩
  have j : a (s.swap i) ≤ other (A.cell o hb) a i := by
    unfold other
    apply le_trans _ (single_le_sum (fun j _ => mul_nonneg
      (by split <;> norm_num) (p j)) (mem_univ (s.swap i)))
    rw [if_pos u,one_mul]
  linarith only [mul_le_mul_of_nonneg_left j r.le,mul_nonneg r.le (p (s.swap i))]

end YMCS.Gibbs
end
