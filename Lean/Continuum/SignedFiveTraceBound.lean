import SignedFiveAllBlank
/-! All intervening heat powers can be counted in the trace, for arbitrary complex insertions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {D : Cut.Frame T} {h : ℝ}

lemma Reserved.many (p : Reserved D A h m) (L : List (Mat I × ℕ)) :
    Reserved D (A * (L.map (fun z : Mat I × ℕ => z.1 * T^z.2)).prod)
      (h * (L.map (fun z : Mat I × ℕ => ‖z.1‖)).prod) (m + (L.map Prod.snd).sum) := by
  induction L generalizing A h m with
  | nil => simpa using p
  | cons z l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,← mul_assoc,
      ← Nat.add_assoc]
    exact ih ((p.mark z.1).waiting z.2)

theorem all_gaps (p : T.PosSemidef) (L : List (Mat I × ℕ)) :
    ‖(L.map (fun z : Mat I × ℕ => z.1 * T^z.2)).prod.trace‖ ≤
      (L.map (fun z : Mat I × ℕ => ‖z.1‖)).prod * (T^(L.map Prod.snd).sum).trace.re := by
  simpa only [Matrix.one_mul,one_mul,zero_add] using
    ((reserve_one (frame p)).many L).finish

end YMCS.Marked.Shell.LocalPhase
end
