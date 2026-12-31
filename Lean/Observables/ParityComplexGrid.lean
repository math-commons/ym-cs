import ParityComplexReading
/-!
# A local test involving only moments of quadratic fields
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

def momentsAt (δ : ℝ) :=
  let v₀ := t.edge i
  let m := A.gaussState t ht q i
  ∃ F : Account v₀.first, Tracks F v₀.w.J m ∧
    v₀.scalarTest (t.pairCores q i) ht (t.onInput i) m (t.priorBond i) F (A.markScale t) δ

def momentWindow (δ : ℝ) (b n : ℕ) :=
  ∀ j ∈ middle A.h.n w b, ∀ i, A.earlier j n ≤ i → i < j → A.momentsAt t ht q i δ

def momentCost (r : Rule S.setup) := orderCost r + Passage.scalarCharge r

include shared in
theorem moments_order {δ η : ℝ} (c : A.momentsAt t ht q i δ)
    (h : momentCost r * running (L:=L) (separationIndex v l u) g + δ ≤ η) :
    A.checksAt t ht q i η := by
  obtain ⟨F,j,k⟩ := c
  obtain ⟨v₀⟩ := ((t.edge i).w.old (t.edge i).d).has_rows
  have p := (t.edge i).response_test (t.pairCores q i) ht (t.onInput i)
    (A.gaussState t ht q i) (t.paired_input ht (A.paired_start t) q i) (t.priorBond i)
    (q i) (shared i) F j v₀ k
  refine ⟨v₀,fun u₀ d => (p u₀ d).trans ?_⟩
  rw [momentCost,add_mul] at h
  exact le_trans (add_le_add_left (add_le_add_left
    (order_bound r (t.edge i).w.hz (t.edge i).w.xp) _) _) h

include shared in
theorem moments_window {δ η : ℝ} {n : ℕ} (c : A.momentWindow t ht q δ b n)
    (h : momentCost r * running (L:=L) (separationIndex v l u) g + δ ≤ η) :
    A.orderWindow t ht q η b n := by
  intro j y i a d
  exact A.moments_order t ht q i shared (c j y i a d) h

#print axioms moments_order
#print axioms moments_window
end Aligned
end YMCS.Torus.ParityClover.Grid
end
