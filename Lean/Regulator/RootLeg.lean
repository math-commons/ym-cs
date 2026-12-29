import AxialFaces
import GridProof
/-! Use the signed coordinate paths of CenteredPaths in the actual
exponentially weighted link row norm. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

def gap (x y : Site N) := dist (locate x) (locate y)
lemma gap_nn (x y : Site N) : 0 ≤ gap x y := dist_nonneg

lemma walk_mass (F : ℤ → Row M) (hz : F 0 = 0) (n : ℤ)
    (k : ∀ j : ℤ, j.natAbs ≤ n.natAbs → mass l r x (F (j+1) - F j) ≤ a) :
    mass l r x (F n) ≤ n.natAbs*a := by
  induction n using Int.induction_on with
  | zero => simp [hz,mass]
  | succ m ih =>
    have u := ih fun j h => k j (by omega)
    have h := (Axial.plus x _ _).trans (add_le_add (k m (by omega)) u)
    rw [sub_add_cancel] at h
    rw [show ((m:ℤ)+1).natAbs = (m:ℤ).natAbs+1 by omega,Nat.cast_add,Nat.cast_one]
    exact h.trans_eq (by ring)
  | pred m ih =>
    have u := ih fun j h => k j (by omega)
    have t := k (-(m:ℤ)-1) le_rfl
    rw [sub_add_cancel] at t
    have h := (mass_minus l r x _ _).trans (add_le_add u t)
    rw [sub_sub_cancel] at h
    rw [show (-(m:ℤ)-1).natAbs = (-(m:ℤ)).natAbs+1 by omega,Nat.cast_add,Nat.cast_one]
    exact h.trans_eq (by ring)

def around (o x : Site N) (y : Site N) := gap y x ≤ 4*(gap x o + 1)

lemma gauge_mass (ha : 0 ≤ a) (h : ∀ y, around o x y → ∀ i, mass l r x (A y i) ≤ a) :
    mass l r x (Ward.Path.gauge o x A) ≤ 3*(gap x o+1)*a := by
  have k := actualGrid (fine l M)
  obtain ⟨s,t,u⟩ := three k o x x (le_add_of_nonneg_right zero_le_one)
  have part (v : Site (fine l M)) (j : Axis) (p : segment o x v j locate x) :
      mass l r x (leg A v j (Ward.Path.offset o x j)) ≤ (gap x o + 1)*a := by
    refine (walk_mass x (leg A v j) (Ward.Path.start _) _ ?_).trans
      (mul_le_mul_of_nonneg_right ((k.axis o x j).trans (le_add_of_nonneg_right zero_le_one)) ha)
    intro m hm
    rw [leg,Ward.Path.step,leg,add_sub_cancel_left]
    exact h _ (p m hm) _
  exact (Axial.plus x _ _).trans ((add_le_add ((Axial.plus x _ _).trans
    (add_le_add (part _ _ s) (part _ _ t))) (part _ _ u)).trans_eq (by ring))

lemma residual_mass (ha : 0 ≤ a)
    (h : ∀ y, around o x y → ∀ i j, mass l r x (curl A y i j) ≤ a)
    (i : Axis) (hc : close o x i) :
    mass l r x (A x i - Ward.Path.gradient o x A i) ≤ 2*(gap x o + 1)*a := by
  have k := actualGrid (fine l M)
  obtain ⟨_,t,u⟩ := three k o x x (le_add_of_nonneg_right zero_le_one)
  have part (v : Site (fine l M)) (j : Axis) (p : segment o x v j locate x) :
      mass l r x (strip A v i j (Ward.Path.offset o x j)) ≤ (gap x o + 1)*a := by
    refine (walk_mass x (strip A v i j) (strip_zero ..) _ ?_).trans
      (mul_le_mul_of_nonneg_right ((k.axis o x j).trans (le_add_of_nonneg_right zero_le_one)) ha)
    intro m hm
    rw [strip_step]
    exact h _ (p m hm) _ _
  have rev (v : Row M) : mass l r x (-v) = mass l r x v := by simp [mass]
  rw [← rev,neg_sub]
  have split : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i
  have z := gap_nn x o
  rcases split with rfl|rfl|rfl
  · rw [across₀ o x A hc]
    exact (Axial.plus x _ _).trans ((add_le_add (part _ _ t) (part _ _ u)).trans_eq (by ring))
  · rw [across₁ o x A hc]
    exact (part _ _ u).trans (by nlinarith)
  · rw [across₂ o x A hc,sub_self]
    simp only [mass,Pi.zero_apply,abs_zero,mul_zero,sum_const_zero]
    positivity

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
