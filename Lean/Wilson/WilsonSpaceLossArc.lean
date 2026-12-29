import WilsonSpaceLossShift
/-!
# Short axis shifts detect high momentum in either direction
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


def angular : ℝ × ℝ → Area := fun x => (x.1,x.2)

lemma short_chart {V : Set Area} (v : V ∈ 𝓝 (0:Area)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ → angular (x,y) ∈ V := by
  have c : Continuous angular :=
    ((show Continuous (fun x:ℝ => (x:UnitAddCircle)) from AddCircle.continuous_mk' _).comp
      continuous_fst).prodMk
      ((show Continuous (fun x:ℝ => (x:UnitAddCircle)) from AddCircle.continuous_mk' _).comp
        continuous_snd)
  obtain ⟨δ,d,b⟩ := Metric.mem_nhds_iff.mp
    (c.continuousAt (x:=0) |>.preimage_mem_nhds v)
  refine ⟨δ/2,half_pos d,?_⟩
  intro x y i j
  apply b
  rw [Metric.mem_ball,Prod.dist_eq]
  simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero] using
    lt_of_le_of_lt (max_le i j) (half_lt_self d)

lemma short_detector (χ : AddChar (Plane.Base N) ℂ) (e : Plane.Base N)
    {L δ : ℝ} (l : 0 < L) (d : 0 < δ) (a : 4/δ < L * phase χ e) :
    ∃ m : ℤ, |(m:ℝ)/L| ≤ δ ∧ 1/2 ≤ phase χ (m • e) := by
  let n := ⌊δ * L⌋₊ + 1
  have b : δ * L < (n:ℝ) := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have c : 4 ≤ n * phase χ e := by
    have u := (div_lt_iff₀ d).mp a
    exact (show 4 ≤ δ * L * phase χ e by linarith only [u]).trans
      (mul_le_mul_of_nonneg_right b.le (norm_nonneg _))
  have j := distant_phase χ e c
  by_contra! h
  have z : (∑ i ∈ range n, (1-(χ (i • e)).re)) < ∑ _i ∈ range n, (1/2:ℝ) := by
    apply sum_lt_sum_of_nonempty (show (range n).Nonempty from ⟨0,mem_range.mpr (Nat.succ_pos _)⟩)
    intro i p
    have k : i ≤ ⌊δ * L⌋₊ := Nat.le_of_lt_succ (mem_range.mp p)
    have q : |((i:ℤ):ℝ)/L| ≤ δ := by
      rw [Int.cast_natCast,abs_of_nonneg (by positivity),div_le_iff₀ l]
      exact (Nat.cast_le.mpr k).trans (Nat.floor_le (by positivity))
    refine (phase_cost _ _).2.trans_lt ?_
    simpa using h i q
  rw [sum_const,card_range,nsmul_eq_mul] at z
  linarith only [j,z]

#print axioms short_chart
#print axioms short_detector
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
