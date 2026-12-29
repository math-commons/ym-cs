import PathConditions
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

open Conversion
variable {J : ℝ} (ds : Conversion.Disk t J)


theorem feasible (l : ℕ+) : Feasible l := by
  obtain ⟨J,_,b⟩ := Conversion.disks
  obtain ⟨δ,p,v⟩ := (nhdsGT_basis_Ioc (0:ℝ)).eventually_iff.mp b
  have e := breadth_pos
  refine ⟨l.val,floorGap l,matrixCost l,1/l.val,min δ (min 1 (1/4/breadth)),
    by positivity,floor_pos l,floor_small l,matrix_nn l,by positivity,by positivity,?_⟩
  intro r h a t q y
  obtain ⟨c,w⟩ := le_min_iff.mp y
  obtain ⟨i,j⟩ := le_min_iff.mp w
  have sm : travelRadius t ≤ 1/4 := by
    rw [travelRadius,mul_comm]
    exact (le_div_iff₀ e).mp j
  exact all_legs h ⟨a,q,i,sm⟩ (v ⟨q,c⟩)

/-- The signed grid comparison on the compact-link regulator.  The
cutoff-independent constants are chosen before the radii, level and periods. -/
theorem actual_grid (l : ℕ+) :
    ∃ α δ C : ℝ, 0 < α ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ {r : ℝ} (h : 0 < r), r ≤ α → ∀ {t : ℝ}, 0 < t → t ≤ δ →
        ∀ k : ℤ, Grid l h t k (k.natAbs*C) :=
  from_matrices (feasible l)
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
