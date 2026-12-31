import ParityBondPath
/-!
# Telescoping the transported pair error up to a given input
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Linked
variable (t : Linked r X ρ initial h)
variable (G : ∀ i : Fin (h.n+1), (t.edge i).first.Tangent → ℝ)
    (D : ∀ i : Fin (h.n+1), (t.edge i).last.Tangent → ℝ)

theorem lifted_sum (base : ∀ A, G 0 A = 0)
    (step : ∀ i j (n : i.val + 1 = j.val) A,
      let B := Frame.pullTangent (t.join i j n) A
      G j A = G i (lowLift (t.edge i).w.D B) + D i B)
    (j : Fin (h.n+1)) (A : (t.edge j).first.Tangent) (x : t.LiftedFields)
    (y : t.Lifts j A x) :
    G j A = ∑ i ∈ Finset.Iio j, D i (t.exitAt i x) := by
  rw [← y.1]
  suffices b : ∀ k : Fin (h.n+1), k ≤ j → G k (x k) = ∑ i ∈ Finset.Iio k, D i (t.exitAt i x)
    from b j le_rfl
  intro k
  induction k using Fin.induction with
  | zero =>
    intro _
    rw [base,show Finset.Iio (0:Fin (h.n+1)) = ∅ by ext; simp,sum_empty]
  | succ k ih =>
    intro hk
    have d : k.castSucc < k.succ := Nat.lt_succ_self k.val
    have m : Finset.Iio k.succ = insert k.castSucc (Finset.Iio k.castSucc) := by
      ext i
      rw [mem_Iio,mem_insert,mem_Iio,← Fin.val_inj]
      change i.val < k.val+1 ↔ i.val = k.val ∨ i.val < k.val
      omega
    have a := step k.castSucc k.succ rfl (x k.succ)
    dsimp only at a
    rw [← t.exit_eq k.castSucc k.succ rfl x,← y.2 k.castSucc (d.trans_le hk),
      ih (d.le.trans hk)] at a
    rw [m,sum_insert (by simp),a,add_comm]

#print axioms lifted_sum
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
