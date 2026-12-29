import StationaryDepth
import PairAngles
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open WilsonFree (Six take take_zero)
open Angular (get put put_at put_zero get_one back get_at)
open YMCS.LocalTaylor

def mixed (v : Six → ℝ) := put (take v true) * link (take v false)

lemma mixed_zero : mixed 0 = 1 := by
  rw [mixed,take_zero,take_zero,put_zero,link_regular.2.1,one_mul]

lemma mixed_at : LinkAt mixed 0 := by
  have t (b : Bool) : ContDiffAt ℝ ω (fun a : Six → ℝ => take a b) 0 :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mp contDiffAt_id (b,i)
  have h : LinkAt (fun a : Six → ℝ => put (take a true)) 0 :=
    by
      intro i j
      exact (put_at i j).comp 0 (t true)
  have g : LinkAt (fun a : Six → ℝ => link (take a false)) 0 :=
    by
      intro i j
      exact (link_regular.1 i j).comp 0 (t false)
  exact h.mul g

def entryAt (b : ℝ) (i : Axis) (v : Six → ℝ) := ((get (mixed v) i/b:ℝ):ℂ)

structure MixedRecipe (b y : ℝ) where
  input : 0 < b
  step : 0 < y
  le : y ≤ b
  coeff : Axis → Series Six
  bound : ∀ i, ‖coeff i‖ ≤ 1
  value : ∀ i, Realizes (entryAt b i) y (coeff i)
  back : ∀ v, Propagation.Box v → link (get (mixed (y • v))) = mixed (y • v)

theorem mix_exists (h : 0 < b) : ∃ y, Nonempty (MixedRecipe b y) := by
  have t : Tendsto mixed (𝓝 0) (𝓝 1) := by
    rw [tendsto_subtype_rng,← mixed_zero]
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (mixed_at i j).continuousAt.tendsto
  have a (i) : ContDiffAt ℝ ω (entryAt b i) 0 :=
    cx ((contDiffAt_pi.mp (get_at mixed_at mixed_zero) i).div_const _)
  have z (i) : entryAt b i 0 = 0 := by simp [entryAt,mixed_zero,get_one]
  choose R p s using fun i => small_cube (a i) (z i) zero_lt_one
  obtain ⟨d,e,u⟩ := Metric.mem_nhds_iff.mp (t.eventually back)
  let v := univ.inf' univ_nonempty R
  have hv : 0 < v := by simp [v,p]
  let y := min (min v b) (d/2)
  have py : 0 < y := lt_min (lt_min hv h) (half_pos e)
  have k : y ≤ min v b := min_le_left _ _
  choose T f g using fun i => s i y py.le
    ((k.trans (min_le_left _ _)).trans (inf'_le R (mem_univ i)))
  refine ⟨y,⟨⟨h,py,k.trans (min_le_right _ _),T,f,g,?_⟩⟩⟩
  intro x hx
  apply u
  have n := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => show ‖x i‖ ≤ 1 from hx i)
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos py]
  exact (mul_le_of_le_one_right py.le n).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self e))

end
end YMCS.Torus.Vacuum.Slice.Continuation
