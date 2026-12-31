import ParityBondHigh
/-!
# The actual real-pair difference is a sum of radial and analytic terms

A single choice of the quadratic angular series works for every
later step and every high field evaluated there.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open YMCS.Curvature.Block YMCS.Degrees YMCS.SeriesGradient Retained
open Torus.WilsonLoop.Marked YMCS.AbsoluteComposition
variable (i j : Fin (A.h.n+1))

abbrev Corrections := (i : Fin (A.h.n+1)) → Series (AngleSlot (t.edge i).w.M)

def testsPair (Y : t.High j) (x : t.LiftedFields) :=
  t.Lifts j ((t.edge j).high (t.pairCores q j) Y) x

theorem lifted_high (Y : t.High j) : ∃ x, A.testsPair t q j Y x :=
  t.lifts j _

theorem pair_sum :
    ∃ F : A.Corrections t,
      (∀ i, PairRemainder (t.system i) (F i)) ∧
      ∀ (j : Fin (A.h.n+1)) (Y : t.High j) (x : t.LiftedFields), A.testsPair t q j Y x →
        (t.signed q j).XY Y - (A.centeredFree t ht q j).XY Y =
          ∑ i ∈ Finset.Iio j, (A.radial t ht q i (t.exitAt i x) +
            A.residual t i (F i) (t.exitAt i x)) := by
  choose F h e using A.pair_update t ht q
  refine ⟨F,h,?_⟩
  intro j Y x d
  rw [A.pair_high t ht q j Y]
  exact t.lifted_sum (A.pairAt t ht q) (fun i B =>
    A.radial t ht q i B + A.residual t i (F i) B)
    (A.pair_start t ht q) e j _ x d

#print axioms lifted_high
#print axioms pair_sum
end Aligned
end YMCS.Torus.ParityClover.Grid
end
