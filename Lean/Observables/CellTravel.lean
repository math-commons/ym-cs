import CellFee

/-!
# Transport of rows along signed paths on any rectangular torus
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)

open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {y : Site M}
    {a b : Row M} {q r : ℝ} {N : Shape}


lemma paid_line (f : Site N → Row M) (o x : Site N) (i : Axis) (n : ℤ)
    (g : ∀ z u, dist (locate z) (locate o) ≤ r →
      Paid p y (f (z + Prediction.d N u) - f z) q)
    (a : dist (locate x) (locate o) + n.natAbs ≤ r) :
    Paid p y (f (walk x i n) - f x) (n.natAbs * q) := by
  have b (t : ℤ) (e : t.natAbs ≤ n.natAbs) :
      dist (locate (walk x i t)) (locate o) ≤ r := by
    refine (dist_triangle _ (locate x) _).trans ?_
    rw [add_comm]
    exact (add_le_add le_rfl ((trip (actualGrid N) x i t).trans (Nat.cast_le.mpr e))).trans a
  induction n using Int.induction_on with
  | zero => simpa [here] using blank p y
  | succ m ih =>
    rw [show ((m:ℤ)+1).natAbs = (m:ℤ).natAbs+1 by omega,Nat.cast_add,Nat.cast_one] at a ⊢
    have u := ih (by linarith) (fun t ht => b t (by omega))
    have v := g (walk x i m) i (b _ (by omega))
    rw [← Ward.Path.next] at v
    rw [add_mul,one_mul,add_comm _ q]
    simpa only [sub_add_sub_cancel] using v.add u
  | pred m ih =>
    rw [show (-(m:ℤ)-1).natAbs = (-(m:ℤ)).natAbs+1 by omega,Nat.cast_add,Nat.cast_one] at a ⊢
    have u := ih (by linarith) (fun t ht => b t (by omega))
    have v := g (walk x i (-(m:ℤ)-1)) i (b _ le_rfl)
    rw [← Ward.Path.next,sub_add_cancel] at v
    rw [add_mul,one_mul,add_comm _ q]
    simpa only [neg_sub,sub_add_sub_cancel] using v.neg.add u

lemma paid_path (f : Site N → Row M) (o z : Site N)
    (g : ∀ x u, dist (locate x) (locate o) ≤ dist (locate z) (locate o) →
      Paid p y (f (x + Prediction.d N u) - f x) q) :
    Paid p y (f z - f o) (dist (locate z) (locate o) * q) := by
  let d := fun i => ((Ward.Path.offset o z i).natAbs : ℝ)
  have e : dist (locate z) (locate o) = d 0 + d 1 + d 2 := by
    change |(1:ℝ)| * Ward.Path.length z o = _
    rw [abs_one,one_mul,Ward.Path.length,Fin.sum_univ_three]
  have a : dist (locate (Ward.Path.first o z)) (locate o) ≤ d 0 :=
    trip (actualGrid N) o 0 _
  have b : dist (locate (second o z)) (locate o) ≤ d 1 + d 0 :=
    (dist_triangle _ _ _).trans (add_le_add (trip (actualGrid N) (Ward.Path.first o z) 1 _) a)
  have e₁ : 0 ≤ d 1 := by unfold d; positivity
  have e₂ : 0 ≤ d 2 := by unfold d; positivity
  have h₀ := paid_line f o o 0 (Ward.Path.offset o z 0) g (by
    rw [dist_self,zero_add,e];exact (le_add_of_nonneg_right e₁).trans (le_add_of_nonneg_right e₂))
  have h₁ := paid_line f o (Ward.Path.first o z) 1 (Ward.Path.offset o z 1) g (by
    rw [e];exact (add_le_add a le_rfl).trans (le_add_of_nonneg_right e₂))
  have h₂ := paid_line f o (second o z) 2 (Ward.Path.offset o z 2) g (by
    rw [e,add_comm (d 0)];exact add_le_add b le_rfl)
  rw [Ward.Path.finish] at h₂
  change Paid p y (f (Ward.Path.first o z) - _) (d 0*q) at h₀
  change Paid p y (f (second o z) - f (Ward.Path.first o z)) (d 1*q) at h₁
  rw [e,show (d 0 + d 1 + d 2)*q = d 2*q+(d 1*q+d 0*q) by ring]
  simpa only [sub_add_sub_cancel] using h₂.add (h₁.add h₀)

#print axioms paid_line
#print axioms paid_path

end YMCS.Descent.Stokes
