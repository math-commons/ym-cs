import LevelPeakTop
/-!
# A patch independent of the field and of the background period
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Peak.Lattice
variable {o x : Site M} {i j : Axis} {e : Site M × Axis}
  {L B C₀ t₀ h₀ m d : ℝ} {S : Set (Field M)}

def peakSites (o : Site M) (d L : ℝ) :=
  zone (YMCS.Peak.Lattice.radius d o) L ×ˢ (univ : Finset Axis)

def peakSize (d L : ℝ) := ⌈(3*L)^3/d^3⌉₊ * 3

theorem peak_card (o : Site M) (hd : 0 < d) (fit : d ≤ L) :
    (peakSites o d L).card ≤ peakSize d L := by
  have z : ((zone (YMCS.Peak.Lattice.radius d o) L).card : ℝ) ≤ (3*L)^3/d^3 := by
    rw [le_div_iff₀ (by positivity : 0 < d^3),mul_comm]
    exact zone_card o hd fit
  rw [peakSites,card_product,card_univ,show Fintype.card Axis = 3 by simp [Axis]]
  exact Nat.mul_le_mul_right _ (Nat.cast_le.mp (z.trans (Nat.le_ceil _)))

theorem peak_fixed (ed : Edit o h L B C₀ U V) (hd : d ≤ h)
    (e : Site M × Axis) (he : e ∉ peakSites o d L) : V e = U e := by
  apply ed.off e.1 e.2
  apply lt_of_not_ge
  intro p
  have z : YMCS.Peak.Lattice.radius d o e.1 ≤ L :=
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans p
  exact he (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,z⟩,mem_univ _⟩)

#print axioms peak_card
#print axioms peak_fixed

end YMCS.Level.PureGuard
