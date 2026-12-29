import BeamTailBound
/-!
# Limit of the drifting sample at the start of the late window
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {B : ∀ i, Cube (n i)}
variable {r s : ℝ} {ν : Label → FiniteMeasure Band} {φ : ℕ → ℕ}

lemma PairGrid.fixed (g : PairGrid B d ν) (j : ℕ) (p : 0 < j) :
    Tendsto (fun i => (B i).reading (j*d i)) atTop (𝓝 (jointHeat ν j)) :=
  ((g true j p).const_mul 2).add ((g false j p).const_mul 3)

theorem Window.stationary (h : Window B d m r) (g : PairGrid B d ν) (p : 0 < r) (b : r < 1) :
    Tendsto (fun i => (B i).reading (m i*d i)) atTop (𝓝 (floorValue ν)) := by
  have a := Real.sqrt_pos.mpr p
  have e : Real.sqrt r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa)
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one a.le e).const_mul (90/(1-Real.sqrt r))
  rw [mul_zero] at v
  have w := (floor_limit ν).comp tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  have z : 0 < ε/3 := by positivity
  obtain ⟨j,⟨y,l⟩,f⟩ := (((eventually_gt_atTop (0:ℕ)).and
    (v.eventually (gt_mem_nhds z))).and (Metric.tendsto_nhds.mp w (ε/3) z)).exists
  filter_upwards [h.grows.eventually (eventually_ge_atTop j),h.fits,h.ratio,
    Metric.tendsto_nhds.mp (g.fixed j y) (ε/3) z] with i t k o x
  have c := ((B i).tailBound p b k o t).trans_lt l
  rw [Real.dist_eq] at x f ⊢
  change |jointHeat ν (j:ℝ) - floorValue ν| < ε/3 at f
  have z₁ := abs_lt.mp c
  have z₂ := abs_lt.mp x
  have z₃ := abs_lt.mp f
  rw [abs_lt]
  constructor <;> linarith

#print axioms PairGrid.fixed
#print axioms Window.stationary

end Beam
end YMCS.Torus.WilsonLoop.Time
