import JetPulse
/-!
# Isolating each coefficient in the first variation at the origin
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.Occurrence YMCS.Degrees YMCS.Evaluation
open Slice.BoundMarks (Live)
variable {l : ℕ+} {M : Shape} {J : Type} {m H ε r : ℝ}

variable (s : Scale l m H) (ε : ℝ) (T : TwoFields.Mixed l M J)
open TwoFields (high low)

theorem pulse_read (a : Live l M J) (e : Slot l M)
    (lo : low a.val = 0) (hi : high a.val = Finsupp.single e 1) :
    piece s ε 0 T 1 (impulse e r) =
      ((ε / scaleHigh s * r : ℝ):ℂ) * entry a.val T := by
  have hd : deg (high a.val) = 1 := by
    simp [hi,deg,AbsoluteComposition.slots]
  unfold piece
  rw [tsum_eq_single a]
  · rw [if_pos hd,TwoFields.combined,TwoFields.both_power,hi,lo]
    change power (fun i => (highArgument (scaleHigh s) ε (impulse e r) i:ℂ))
      (Finsupp.single e 1) * _ * _ = _
    rw [power_pulse,if_pos rfl]
    simp [YMCS.Occurrence.power]
  intro b ne
  split
  next q =>
    rw [TwoFields.combined,TwoFields.both_power]
    by_cases z : low b.val = 0
    · obtain ⟨f,hf⟩ := single_slot q
      have nf : e ≠ f := by
        rintro rfl
        apply ne
        apply Subtype.ext
        apply Finsupp.sumFinsuppEquivProdFinsupp.injective
        exact Prod.ext (hf.trans hi.symm) (z.trans lo.symm)
      rw [hf]
      change power (fun i => (highArgument (scaleHigh s) ε (impulse e r) i:ℂ))
        (Finsupp.single f 1) * _ * _ = _
      rw [power_pulse,if_neg nf,zero_mul,zero_mul]
    rw [show power (0:J → ℂ) (low b.val) = 0 from origin_power z,mul_zero,zero_mul]
  rfl

theorem even_ray (X : Modes l M) (hu : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1)
    (h : ∀ z : ℝ, |z| ≤ 1 → BoundMarks.value s ε (z • X) 0 T =
      BoundMarks.value s ε ((-z) • X) 0 T) :
    piece s ε 0 T 1 X = 0 := by
  have v := Ray.limit s ε 0 T X (by intro j; simp) hu 1
  have n : Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have t := (v.comp n).neg
  have p := (v.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have q := t.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have y : piece s ε 0 T 1 X = -piece s ε 0 T 1 X := by
    apply tendsto_nhds_unique p
    refine q.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz ez
    have v₀ := h z (by simpa using ez)
    rw [Ray.eval,Ray.eval,Complex.ofReal_neg,neg_mul,← mul_neg] at v₀
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz) v₀).symm
  exact neg_eq_self.mp y.symm

#print axioms pulse_read
#print axioms even_ray
end YMCS.Torus.WilsonLoop.Marked.Ball
end
