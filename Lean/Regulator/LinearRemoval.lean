import HighReversal
import ReadReal
import DegreeRay
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.Vertices
open YMCS.Ward
variable {τ : ℝ} (W : Form (Slice.bare l M τ energy 1 1))

section
variable {J : Type} [Fintype J] (G : Series J)

omit [Fintype J] in
lemma unit_reading (u : J → ℝ) (h : ∀ i, |u i| ≤ 1) :
    evaluate (unitPoint u h) G = Scalar.value G u := Scalar.read u G h

omit [Fintype J] in
lemma degree_one (h : entry 0 G = 0) : fromDegree 1 G = G := by
  apply YMCS.Degrees.same
  intro n
  rw [fromDegree,select_entry]
  split
  · rfl
  next e =>
    have z : deg n = 0 := Nat.eq_zero_of_not_pos e
    have v := Scalar.slots_sum n
    rw [card_eq_zero.mp z,sum_empty] at v
    rw [← v,h]

omit [Fintype J] in
lemma ray_small (z : entry 0 G = 0) (u : J → ℝ) (b : ∀ i, |u i| ≤ 1) :
    ∀ᶠ t in YMCS.Ward.line, ‖Scalar.value G (t • u)‖ ≤ 1 := by
  have e := (approach.abs.mul_const ‖G‖)
  have r := e.eventually (gt_mem_nhds (show |(0:ℝ)| * ‖G‖ < 1 by simp))
  filter_upwards [r,approach.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))]
    with t m p
  have a := ray_bound u b G 1 (show |t| ≤ 1 from le_of_lt p)
  rw [degree_one G z,on_ray u G t (inside u b (le_of_lt p)),unit_reading,pow_one] at a
  exact a.trans (le_of_lt m)

theorem no_first (z : entry 0 G = 0)
    (r : ∀ (j : J) (t : ℝ), |t| ≤ 1 →
      Complex.exp (Scalar.value G (t • Scalar.basis j)) =
      Complex.exp (Scalar.value G (t • -Scalar.basis j))) :
    fromDegree 2 G = G := by
  have e : Scalar.Reversible G := by
    intro j
    have b : ∀ i, |Scalar.basis j i| ≤ 1 := fun _ => by unfold Scalar.basis; split <;> simp
    have d : ∀ i, |(-Scalar.basis j) i| ≤ 1 := fun i => by simpa using b i
    refine ⟨fun _ => Scalar.basis j,tendsto_const_nhds,?_⟩
    filter_upwards [ray_small G z _ b,ray_small G z _ d,
      approach.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with t a c ht
    have j₀ := YMCS.RootSplit.branch a c
    rw [Complex.exp_sub,r j t (le_of_lt ht),div_self (Complex.exp_ne_zero _),Complex.log_one] at j₀
    exact sub_eq_zero.mp j₀.symm
  have k : Scalar.value G 0 = 0 := (Scalar.at_zero G).trans z
  apply YMCS.Degrees.same
  intro n
  rw [fromDegree,select_entry]
  split
  · rfl
  next g => exact (Scalar.absent G k e n (lt_of_not_ge g)).symm

end

end
end YMCS.Torus.Vacuum.Comparison
