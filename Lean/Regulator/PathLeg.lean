import PathNoise
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}

open WilsonFree.Layers
variable {X Y : Mat l M} {G : Kernel (fine l M)}

variable (g : Range l h t)

variable (z : Leg l M)

def strideCost (l : ℕ+) := (1+2*hopCost)^l.val
def widthCost (l : ℕ+) := 1+strideCost l+strideCost l

def wide (z : Leg l M) (t : ℝ) : Mat l M :=
  1-liftHop l M t z.j ^ z.r-liftHop l M t z.k ^ z.t

def startAt (z : Leg l M) (t : ℝ) : Mat l M :=
  1 + model M z.D * (model M z.pivot * wide z t - liftHop l M t z.i)

def slope (z : Leg l M) (t : ℝ) : Mat l M :=
  model M z.D * ((1-model M z.pivot)*wide z t)

def initialCost (l : ℕ+) := 1 + 2*1*(2*1*widthCost l + hopCost)
def slopeCost (l : ℕ+) := 2*1*(2*(1+1)*widthCost l)
def matrixCost (l : ℕ+) := initialCost l + slopeCost l

lemma width_nn (l : ℕ+) : 0 ≤ widthCost l := by
  have a := hop_nonneg
  unfold widthCost strideCost
  positivity

lemma initial_nn (l : ℕ+) : 0 ≤ initialCost l := by
  have a := hop_nonneg
  have b := width_nn l
  unfold initialCost
  positivity

lemma matrix_nn (l : ℕ+) : 0 ≤ matrixCost l :=
  add_nonneg (initial_nn l) (by have a := width_nn l; unfold slopeCost; positivity)

include g in
lemma length_bound (M : Shape) (i : Axis) {n : ℕ} (a : n ≤ l.val) :
    BoundAt h t (strideCost l) (liftHop l M t i ^ n) (WilsonFree.kernel 1 i ^ n) := by
  apply BoundAt.weaken h g.pos.le (BoundAt.power h g.pos.le (hop_bound_at h g M i) n)
  have u := hop_nonneg
  exact (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_left zero_le_one : 2*hopCost ≤ 1+2*hopCost) n).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) a)

include g in
lemma width_bound : BoundAt h t (widthCost l) (wide z t) (z.wide 1) :=
  BoundAt.minus h (BoundAt.minus h (unit_bound h g.pos.le l M) (length_bound h g M z.j z.rmax))
    (length_bound h g M z.k z.tmax)
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
