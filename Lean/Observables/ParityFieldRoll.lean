import ParityFieldStep
/-!
# Transporting just the extra Gaussian covariances over a window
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


def through (r₀ : ℕ) : (n : ℕ) → (j : Fin (A.h.n+1)) → (t.edge j).first.Tangent → ℝ
  | 0, _, _ => 0
  | n+1, j, B =>
    if h : 0 < j.val then
      let o : Fin (A.h.n+1) := ⟨j.val-1,by omega⟩
      have e : o.val+1 = j.val := by dsimp [o]; omega
      through r₀ n o (t.retreat o j e B) +
        A.extraPair t ht q o r₀ (Frame.pullTangent (t.join o j e) B)
    else 0

variable (i j : Fin (A.h.n+1)) (r₀ n : ℕ)
lemma through_next (e : i.val+1 = j.val) (B : (t.edge j).first.Tangent) :
    A.through t ht q r₀ (n+1) j B = A.through t ht q r₀ n i (t.retreat i j e B) +
      A.extraPair t ht q i r₀ (Frame.pullTangent (t.join i j e) B) := by
  rw [through,dif_pos (show 0 < j.val by omega)]
  have h : (⟨j.val-1,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin (A.h.n+1)) = i := Fin.ext (by dsimp; omega)
  subst i
  rfl

theorem through_quad (h : n ≤ j.val) :
    QuadPoly (A.through t ht q r₀ n j) := by
  induction n generalizing j with
  | zero =>
    rw [show A.through t ht q r₀ 0 j = fun _ => 0 from rfl]
    exact ⟨.const _,by intro _ _; ring⟩
  | succ n ih =>
    let i : Fin (A.h.n+1) := ⟨j.val-1,by omega⟩
    have e : i.val+1 = j.val := by dsimp [i]; omega
    have a := (ih i (by omega)).pull (t.retreat i j e)
    have b := (A.extra_quad t ht q i r₀).pull (Frame.pullLinear (t.join i j e))
    have z (B) := (A.through_next t ht q i j r₀ n e B).trans (congrArg
      (fun C => A.through t ht q r₀ n i (t.retreat i j e B) + A.extraPair t ht q i r₀ C)
      (Frame.pullLinear_apply (t.join i j e) B).symm)
    rw [funext z]
    exact ⟨a.1.add b.1,a.2.add b.2⟩

#print axioms through_next
#print axioms through_quad
end Aligned
end YMCS.Torus.ParityClover.Grid
end
