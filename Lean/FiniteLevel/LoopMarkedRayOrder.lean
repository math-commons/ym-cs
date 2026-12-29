import LoopMarkedRayRead

/-!
# Every finite radial order follows from a one-variable physical limit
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

lemma zero_piece : piece s ε x T 0 X = 0 := by
  suffices (∑' _a : Live l M J, (0:ℂ)) = piece s ε x T 0 X by simpa using this.symm
  apply tsum_congr
  intro a
  have p : 1 ≤ order a := a.property
  exact (if_neg (show order a ≠ 0 by omega)).symm

include hx hu

lemma drop (n : ℕ) (zero : ∀ j < n, piece s ε x T j X = 0)
    {z : ℝ} (hz : |z| ≤ 1) :
    BoundMarks.value s ε (z • X) x T = (z:ℂ)^n * tail s ε x T X n z := by
  induction n with
  | zero =>
    rw [eval,pow_zero,one_mul,split s ε x T X hx hu 0 hz,zero_piece,zero_add]
  | succ n ih =>
    rw [ih (by intro j hj; exact zero _ (by omega)),split s ε x T X hx hu n hz,
      zero n (by omega),zero_add,pow_succ,mul_assoc]

theorem through (n : ℕ) {w : ℂ}
    (h : Tendsto (fun z : ℝ => BoundMarks.value s ε (z • X) x T / (z:ℂ)^n)
      (𝓝[≠] 0) (𝓝 w)) :
    (∀ j < n, piece s ε x T j X = 0) ∧ piece s ε x T n X = w := by
  have low : ∀ j < n, piece s ε x T j X = 0 := by
    induction n generalizing w with
    | zero => intro j hj; omega
    | succ n ih =>
      have c : Tendsto (fun z : ℝ => (z:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
          (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      have v := c.mul h
      rw [zero_mul] at v
      have u : Tendsto (fun z : ℝ => BoundMarks.value s ε (z • X) x T / (z:ℂ)^n)
          (𝓝[≠] 0) (𝓝 0) := by
        refine v.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have nz : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
        rw [pow_succ]
        field_simp
      intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with g|g
      · exact ih u j g
      subst j
      refine tendsto_nhds_unique
        ((limit s ε x T X hx hu n).mono_left
          (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) (u.congr' ?_)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz ez
      have nz : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      rw [drop s ε x T X hx hu n (ih u) (by simpa using ez)]
      field_simp
  refine ⟨low,tendsto_nhds_unique
    ((limit s ε x T X hx hu n).mono_left
      (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) (h.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz ez
  have nz : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  rw [drop s ε x T X hx hu n low (by simpa using ez)]
  field_simp

#print axioms zero_piece
#print axioms drop
#print axioms through
end YMCS.Torus.WilsonLoop.Marked.Ray
