import ParityMomentDefect
/-!
# Transfer of the finite window test to unconditioned Gaussian fields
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
variable (k : Option (Fin 2))
open YMCS.Curvature.Jet
open Phase
variable (shared : t.SharedReadings q)

def fieldsAt (δ : ℝ) :=
  let v₀ := t.edge i
  let m := A.gaussState t ht q i
  ∃ F : Account v₀.first, Tracks F v₀.w.J m ∧
    v₀.fieldTest (t.pairCores q i) ht m (t.priorBond i) F (A.markScale t) δ

def fieldWindow (δ : ℝ) (b n : ℕ) :=
  ∀ j ∈ middle A.h.n w b, ∀ i, A.earlier j n ≤ i → i < j → A.fieldsAt t ht q i δ

include shared in
theorem fields_window {δ : ℝ} {n : ℕ} (c : A.fieldWindow t ht q δ b n) :
    A.momentWindow t ht q δ b n := by
  intro j r i a d
  obtain ⟨F,h,k⟩ := c j r i a d
  exact ⟨F,h,(t.edge i).fields_suffice (t.pairCores q i) ht (t.onInput i)
    (A.gaussState t ht q i) (t.paired_input ht (A.paired_start t) q i) (t.priorBond i)
    (q i) (shared i) F h (A.quadratic_states t ht q i) k⟩

#print axioms fields_window
end Aligned
end YMCS.Torus.ParityClover.Grid
end
