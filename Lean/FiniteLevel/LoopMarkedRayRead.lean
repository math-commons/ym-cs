import LoopMarkedRayTail

/-!
# Identification of the high coefficients from a physical second variation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ray
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
open Slice.BoundMarks (Live)
open YMCS.Degrees YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (ε : ℝ) (x : J → ℂ) (T : TwoFields.Mixed l M J) (X : Modes l M)
variable (hx : disk x) (hu : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1)

include hx hu

theorem through_two {w : ℂ}
    (h : Tendsto (fun z : ℝ => BoundMarks.value s ε (z • X) x T / (z:ℂ)^2)
      (𝓝[≠] 0) (𝓝 w)) :
    piece s ε x T 1 X = 0 ∧ piece s ε x T 2 X = w := by
  have c : Tendsto (fun z : ℝ => (z:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have v : Tendsto (tail s ε x T X 1) (𝓝[≠] 0) (𝓝 0) := by
    have k := c.mul h
    rw [zero_mul] at k
    refine k.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have nz : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    rw [eval]
    field_simp
  have y := ((limit s ε x T X hx hu 1).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have p := tendsto_nhds_unique y v
  refine ⟨p,tendsto_nhds_unique
    ((limit s ε x T X hx hu 2).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) (h.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz ez
  have nz : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  rw [eval,split s ε x T X hx hu 1 (by simpa using ez),p,zero_add]
  field_simp

omit hx hu in
lemma ball_scale {r : ℝ} (a : X ∈ Gibbs.box (Free l M) r)
    {z : ℝ} (g : |z| ≤ 1) : z • X ∈ Gibbs.box (Free l M) r := by
  rw [box_balls] at a ⊢
  intro i
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) g).trans (a i)

#print axioms through_two
#print axioms ball_scale
end YMCS.Torus.WilsonLoop.Marked.Ray

