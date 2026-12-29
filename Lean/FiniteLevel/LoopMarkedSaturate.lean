import LoopMarkedColumn

/-!
# Testing the absolute row sum along an allowed simultaneous pulse
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction



def mass (P : Map ι) := ∑ i, |scalar (rows P) i|

def line (P : Map ι) (r : ℝ) (i : ι) : T :=
  (if 0 ≤ scalar (rows P) i then r else -r) • unit 0

omit [Fintype ι] in
lemma line_ball (P : Map ι) (h : 0 ≤ r) : line P r ∈ Gibbs.box ι r := by
  intro i
  have e : ‖unit 0‖ = 1 := by
    have d : ‖unit 0‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [unit]
    nlinarith [norm_nonneg (unit 0)]
  change line P r i ∈ Metric.closedBall (0:T) r
  rw [Metric.mem_closedBall,dist_zero_right,line,norm_smul,e,mul_one,Real.norm_eq_abs]
  split <;> simp [abs_of_nonneg h]

lemma saturated (P : Map ι) (h : natural P) :
    P (line P r) = (r * mass P) • unit 0 := by
  have e : line P r = ∑ i, (if 0 ≤ scalar (rows P) i then r else -r) • pulse i 0 := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply]
    rw [sum_eq_single j]
    · simp [line,pulse]
    · intro i _ n; simp [pulse,n]
    · simp
  rw [e,map_sum,mass,mul_sum,sum_smul]
  refine sum_congr rfl ?_
  intro i _
  rw [map_smul,← row_value P,h.equivariant.diagonal,smul_smul]
  change ((if 0 ≤ scalar (rows P) i then r else -r) * scalar (rows P) i) • unit 0 = _
  split
  · rw [abs_of_nonneg (by assumption)]
  · rw [abs_of_neg (lt_of_not_ge (by assumption)),neg_mul,mul_neg]

lemma pairing_le (P : Map ι) : pairing P P ≤ mass P ^ 2 := by
  rw [mass,pow_two,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h : |scalar (rows P) i| ≤ mass P :=
    single_le_sum (fun j _ => abs_nonneg (scalar (rows P) j)) (mem_univ i)
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))

#print axioms line_ball
#print axioms saturated
#print axioms pairing_le
end YMCS.Torus.WilsonLoop.Marked.Ball

