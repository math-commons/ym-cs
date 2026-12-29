import LevelFundLinks
/-!
# Local plaquette control of a pair of permuted paths
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Spread
open YMCS.Ward.Path YMCS.LatticePaths
open ScoreRows.Propagation.VacuumDensity
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.TreeQuotient (segment rev)
variable {l : ℕ+} {M : Shape} {U : Field M} {Y : Field (fine l M)}
  {x o : Site M} {i j : Axis} {p q : List Dir} {ε a b c : ℝ} {m n : ℕ}
theorem perm (e : p.Perm q) (h : Torus.near U x (p.length+q.length+2) ε) (he : 0 ≤ ε) :
    op.d ((links U).along x p) ((links U).along x q) ≤
      ((p.length:ℝ)+q.length)^2 * ε := by
  apply (links U).across op x p q he
  · rw [Links.endAt,Links.endAt,(e.map _).sum_eq]
  · exact perm_closed _ e
  · exact local_squares U x _ h

lemma detour (p q : List Dir) (h : Torus.near U x (2*(p.length+q.length)+2) ε)
    (he : 0 ≤ ε) :
    op.d ((links U).along x (p ++ (q ++ rev p))) ((links U).along x q) ≤
      (2*((p.length:ℝ)+q.length))^2 * ε := by
  have z := perm (U:=U) (x:=x) (List.perm_append_comm (l₁ := p) (l₂ := q))
    (fun w hw => h w (by simp only [List.length_append] at hw; omega)) he
  have m : (links U).endAt x (p ++ q) = (links U).endAt ((links U).endAt x q) p := by
    simp [Links.endAt,add_comm,add_left_comm]
  rw [← List.append_assoc,Links.join,m]
  change op.d (_ * (links U).along _ ((links U).backward p)) _ ≤ _
  rw [((links U).reverse_along _ p).1,← op.right ((links U).along ((links U).endAt x q) p),
    mul_assoc,inv_mul_cancel,mul_one,← Links.join]
  refine z.trans_eq ?_
  simp only [List.length_append,Nat.cast_add]
  ring

#print axioms perm
#print axioms detour

end Spread

end YMCS.Level.PureGuard
