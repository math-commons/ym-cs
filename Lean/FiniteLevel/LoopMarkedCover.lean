import LoopMarkedBell

/-!
# The clipped product integral of the local moment envelope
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

variable [LinearOrder ι] [Fintype ι] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    {B : Finset ι} {x : ι} (hx : x ∈ B)

open YMCS.Conditioned

lemma cap_pos (P : Parameters) : 0 < P.δ/P.t := div_pos (P.tp.trans_le P.td) P.tp

include dim row
lemma beacon_bound (i : ι) :
    Integrable (fun X : ι → E => beacon P (X i)) (Conditioned.product μ (P.δ/P.t)) ∧
    (∫ X : ι → E, beacon P (X i) ∂Conditioned.product μ (P.δ/P.t)) ≤ 24576 := by
  letI := prob μ (cap_pos P)
  let D := V.family P (fixed V P row)
  have h : ∀ y ∈ Metric.closedBall (0:E) (P.δ/P.t), D.Q y = max 1 ‖y‖ := by
    intro y hy
    change Input.Q P y = _
    rw [Input.Q,Input.clip,if_pos (by simpa [Metric.mem_closedBall] using hy)]
  have p : MeasurePreserving (fun X : ι → E => X i) (Conditioned.product μ (P.δ/P.t))
      (law μ (P.δ/P.t)) :=
    measurePreserving_eval (fun _ : ι => law μ (P.δ/P.t)) i
  have t : Integrable (beacon P) (law μ (P.δ/P.t)) := bell_integrable D
  refine ⟨p.integrable_comp_of_integrable t,?_⟩
  have b : (∫ x, beacon P x ∂law μ (P.δ/P.t)) ≤ 24576 := Conditioned.moment μ D (cap_pos P) dim h
  rw [← p.map_eq] at b t
  rw [integral_map p.measurable.aemeasurable t.aestronglyMeasurable] at b
  exact b

set_option maxHeartbeats 480000 in
theorem cover_bound {n : ℕ} (hn : 0 < n) (h : highOrder V m = n) :
    Integrable (cover V P m n) (Conditioned.product μ (P.δ/P.t)) ∧
    (∫ X, cover V P m n X ∂Conditioned.product μ (P.δ/P.t)) ≤ 1/16 := by
  have hi := beacon_bound V P μ dim row
  let g : ι → (ι → E) → ℝ := fun i X => beacon P (X i)
  have gi : ∀ i ∈ used V m, Integrable (g i) (Conditioned.product μ (P.δ/P.t)) :=
    fun i _ => (hi i).1
  have s := integrable_finsetSum (used V m) gi
  refine ⟨s.const_mul ((n:ℝ)/parcel n),?_⟩
  unfold cover
  rw [integral_const_mul,integral_finsetSum (used V m) gi]
  have q := zero_lt_one.trans_le (parcel_one hn)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=used V m) (fun i _ => (hi i).2))
    (by positivity : 0 ≤ (n:ℝ)/parcel n)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have a : ((used V m).card:ℝ) ≤ 3*(n:ℝ) := by
    exact_mod_cast (used_count V m).trans_eq (congrArg (3*·) h)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 24576))
    (by positivity : 0 ≤ (n:ℝ)/parcel n)).trans ?_
  unfold parcel
  field_simp
  norm_num

#print axioms beacon_bound
#print axioms cover_bound
end YMCS.Torus.WilsonLoop.Marked.High
