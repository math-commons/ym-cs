import CloverShellRotorTensor
/-! Every oriented clover is determined within three fine lattice units, including wraparound and short periods. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Ward.Path
variable {N : Shape} {Y Z : Field N} {y : Site N}

lemma back_bound (x : Site N) (i : Axis) (s : Bool) :
    dist (locate (back x i s)) (locate x) ≤ 1 := by
  cases s
  · simp [back]
  have h := WilsonFree.step_len (back x i true) i
  have e : Torus.step (back x i true) i = x := by
    simp [Torus.step,back]
  rw [e] at h
  exact h

lemma leaf_local (h : ∀ z i, dist (locate z) (locate y) ≤ 3 → Y (z,i) = Z (z,i))
    (i j : Axis) (s t : Bool) : leaf Y y i j s t = leaf Z y i j s t := by
  let u := back y j t
  let z := back u i s
  have b : dist (locate u) (locate y) ≤ 1 := back_bound _ _ _
  have c : dist (locate z) (locate y) ≤ 2 := (dist_triangle _ (locate u) _).trans
    ((add_le_add (back_bound _ _ _) b).trans_eq (by norm_num))
  have a (k) : dist (locate (Torus.step z k)) (locate y) ≤ 3 :=
    (dist_triangle _ (locate z) _).trans ((add_le_add
      (show dist (locate (Torus.step z k)) (locate z) ≤ 1 by
        rw [dist_comm]; exact WilsonFree.step_len _ _) c).trans_eq (by norm_num))
  have d : face Y z i j = face Z z i j := by
    rw [face,face,h z i (by linarith),h _ j (a i),h _ i (a j),h z j (by linarith)]
  have e : Torus.path Y y j t = Torus.path Z y j t := by
    rw [Torus.path,Torus.path,h u j (by linarith)]
  have f : Torus.path Y u i s = Torus.path Z u i s := by
    rw [Torus.path,Torus.path,h z i (by linarith)]
  unfold leaf
  dsimp only
  rw [d,e,f]

lemma tensor_local (h : ∀ z i, dist (locate z) (locate y) ≤ 3 → Y (z,i) = Z (z,i))
    (β : ℝ) (a : Label) : Torus.Y β Y y a = Torus.Y β Z y a := by
  simp only [Torus.Y,clover,leaf_local h]

end
end YMCS.Torus.Vacuum.Comparison
