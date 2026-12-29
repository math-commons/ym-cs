import LoopMarkedLeadingDiff

/-!
# A uniform remainder two orders above the first changed coefficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} {d : (α →₀ ℕ) → ℕ}
    {v w : YMCS.Evaluation.Value (α →₀ ℕ)} {n : ℕ}
    (add : ∀ i j, d (i+j) = d i + d j) (zero : d 0 = 0)
    {X Y : Taylor α} {z u : ℂ}
open YMCS.Curvature.Jet
variable {ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (p q : α → ℂ) (hp : ∀ a, ‖p a‖ ≤ 1) (hq : ∀ a, ‖q a‖ ≤ 1)
variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (B : Finset ι) (live : IsUnit (high (label V) P μ B))
variable (x : ι) (hx : x ∈ B)
    (base : SameBelow V P p q μ B n)
    (off : SameBelow V P p q μ (B.erase x) (n+1))
open YMCS.Marked.Rows

def deletionLog :=
  Complex.log (actual V P μ B p / actual V P μ (B.erase x) p)

include hp hq dim row hx base off in
theorem first_tail (sl : P.t < P.u) (odd : Odd (n+1)) :
    HasSum (fun m => if n+2 ≤ highOrder V m then
      (power p m - power q m) * coeff V P μ B x m else 0)
      (deletionLog V P p μ B x - deletionLog V P q μ B x - integralChange V P p q μ B n) := by
  have a := (coefficients V P μ dim row sl hx).2.2
  have v₁ := ((a p hp).2.2).sub ((a q hq).2.2)
  refine (v₁.sub (change_before_next V P p q hp hq μ dim row B x hx base off sl odd)).congr_fun ?_
  intro m
  simp only [sub_mul]
  split_ifs <;> first | omega | ring

variable (s : Spare P)
    (r : Row V (twice P s))
    (he : SameBelow V (twice P s) p q μ B n)
    (ho : SameBelow V (twice P s) p q μ (B.erase x) (n+1))

include hp hq dim r hx he ho in
theorem first_cost (odd : Odd (n+1)) {η : ℝ} (c : 0 ≤ η)
    (fit : ∀ m, ‖power p m - power q m‖ ≤ η) :
    let Q := twice P s
    ‖deletionLog V Q p μ B x - deletionLog V Q q μ B x - integralChange V Q p q μ B n‖ ≤
      η * (expense P.δ (n+2) * P.t^(n+2)) := by
  let Q := twice P s
  have a := first_tail V Q p q hp hq μ dim r B x hx he ho (still_open P s) odd
  have z := (coefficients V Q μ dim r (still_open P s) hx).1
  have b := (z.indicator {m | n+2 ≤ highOrder V m}).hasSum.mul_left η
  have g := absolute_tail V P s μ dim r hx (n+2) (by omega)
  change ‖deletionLog V Q p μ B x - deletionLog V Q q μ B x - integralChange V Q p q μ B n‖ ≤ _
  simp only [Set.indicator,Set.mem_setOf_eq] at b
  rw [← a.tsum_eq]
  refine le_trans (tsum_of_norm_bounded b ?_) (mul_le_mul_of_nonneg_left g c)
  intro m
  split
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (fit _) (norm_nonneg _))
  simp

#print axioms first_tail
#print axioms first_cost
end YMCS.Torus.WilsonLoop.Marked.High

