import SignedLeg

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section
variable {J : Type*} {M : Shape} (ω : Weight (J →₀ ℕ))

lemma neg (x : Series J) : cost ω (-x) = cost ω x := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using scaleCost ω x (-1)

theorem traverse (F : ℤ → Series J) (hz : F 0 = 0) (n : ℤ) {C : ℝ}
    (stepBound : ∀ k : ℤ, k.natAbs ≤ n.natAbs → cost ω (F (k+1)-F k) ≤ C) :
    cost ω (F n) ≤ n.natAbs*C := by
  induction n using Int.induction_on with
  | zero => simp [hz,zeroCost]
  | succ m ih =>
    have u := ih fun k hk => stepBound k (by omega)
    have v := stepBound m (by omega)
    have h := (addCost ω _ _).trans (add_le_add v u)
    rw [sub_add_cancel] at h
    rw [show ((m:ℤ)+1).natAbs = (m:ℤ).natAbs+1 by omega,Nat.cast_add,Nat.cast_one]
    exact h.trans_eq (by ring)
  | pred m ih =>
    have u := ih fun k hk => stepBound k (by omega)
    have v := stepBound (-(m:ℤ)-1) le_rfl
    rw [sub_add_cancel] at v
    have h := (loss ω _ _).trans (add_le_add u v)
    rw [sub_sub_cancel] at h
    rw [show (-(m:ℤ)-1).natAbs = (-(m:ℤ)).natAbs+1 by omega,Nat.cast_add,Nat.cast_one]
    exact h.trans_eq (by ring)

variable (A : Links M (Series J)) (y : Site M) (i j : Axis) (n : ℤ) {C : ℝ}

theorem cost_leg (e : ∀ k : ℤ, k.natAbs ≤ n.natAbs → cost ω (A (walk y j k) j) ≤ C) :
    cost ω (leg A y j n) ≤ n.natAbs * C := by
  apply traverse ω (leg A y j) (start _) n
  intro k hk
  rw [leg,step,leg,add_sub_cancel_left]
  exact e k hk

theorem cost_strip (e : ∀ k : ℤ, k.natAbs ≤ n.natAbs →
    cost ω (curl A (walk y j k) i j) ≤ C) :
    cost ω (strip A y i j n) ≤ n.natAbs * C := by
  apply traverse ω (strip A y i j) (strip_zero ..) n
  intro k hk
  rw [strip_step]
  exact e k hk

end
end YMCS.Ward.Path
