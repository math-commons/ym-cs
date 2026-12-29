import PathLeg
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


def flatStart (z : Leg l M) (V : Field (fine l M)) :=
  1 + z.D*(z.pivot*z.wide V - z.longitudinal V)

def flatSlope (z : Leg l M) (V : Field (fine l M)) :=
  z.D*((1-z.pivot)*z.wide V)

lemma affine (V : Field (fine l M)) (u : ℝ) :
    flatStart z V + u • flatSlope z V = z.atTime V u := by
  rw [flatStart,flatSlope,Leg.atTime,pad,interp,← mul_smul_comm,add_assoc,← mul_add]
  congr 2
  abel

include g
lemma pivot_bound : BoundAt h t 1 (model M z.pivot) z.pivot :=
  masked h g.pos.le (fun x => phase l M z.i x = 0)

lemma idle_bound : BoundAt h t 1 (model M z.D) z.D := by
  obtain ⟨f,e⟩ := z.idle
  rw [e]
  exact masked h g.pos.le f

lemma start_bound : BoundAt h t (initialCost l) (startAt z t) (flatStart z 1) :=
  BoundAt.plus h (unit_bound h g.pos.le l M)
    (BoundAt.times h g.pos.le (idle_bound h g z)
      (BoundAt.minus h (BoundAt.times h g.pos.le (pivot_bound h g z) (width_bound h g z))
        (hop_bound_at h g M z.i)))

lemma slope_bound : BoundAt h t (slopeCost l) (slope z t) (flatSlope z 1) :=
  BoundAt.times h g.pos.le (idle_bound h g z)
    (BoundAt.times h g.pos.le
      (BoundAt.minus h (unit_bound h g.pos.le l M) (pivot_bound h g z)) (width_bound h g z))

lemma line_bound {u : ℝ} (w : u ∈ Set.Icc (0:ℝ) 1) :
    BoundAt h t (matrixCost l) (line (startAt z t) (slope z t) u) (z.atTime 1 u) := by
  rw [← affine]
  exact BoundAt.plus h (start_bound h g z) (BoundAt.scale h g.pos.le (slope_bound h g z) w)
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
