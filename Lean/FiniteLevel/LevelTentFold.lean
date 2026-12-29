import LevelTentAcross
/-!
# A periodic coordinate fold with unit steps and a flat middle segment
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
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
variable {n : ℕ} [NeZero n]

def fold (m : ℕ) (u : ZMod n) := min (2*m) (u + m).valMinAbs.natAbs

lemma one_bound : (1:ZMod n).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  apply (min_le_left _ _).trans
  rw [← Nat.cast_one (R:=ZMod n),ZMod.val_natCast]
  exact Nat.mod_le _ _

lemma fold_step (m : ℕ) (u : ZMod n) :
    fold m (u+1) ≤ fold m u + 1 ∧ fold m u ≤ fold m (u+1) + 1 := by
  have e (z w : ZMod n) : (z+w).valMinAbs.natAbs ≤
      z.valMinAbs.natAbs + w.valMinAbs.natAbs :=
    (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have z := e (u+m) 1
  have y := e (u+m+1) (-1)
  rw [add_neg_cancel_right,ZMod.natAbs_valMinAbs_neg] at y
  have t₀ := one_bound (n:=n)
  unfold fold
  rw [add_right_comm u]
  omega

lemma fold_middle (wide : 4*m ≤ n) (u : ZMod n) (mid : u.valMinAbs.natAbs ≤ m) :
    (fold m u : ℤ) = u.valMinAbs + m := by
  let j := (u.valMinAbs + (m:ℤ)).toNat
  have h : (j:ℤ) = u.valMinAbs + m := by unfold j; omega
  have le : j ≤ 2*m := by omega
  have e : (j:ZMod n) = u + m := by
    rw [← Int.cast_natCast,h,Int.cast_add,ZMod.coe_valMinAbs,Int.cast_natCast]
  have hn : 0 < n := NeZero.pos n
  unfold fold
  rw [← e,ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms fold_step
#print axioms fold_middle

end Tent

end YMCS.Level.PureGuard
