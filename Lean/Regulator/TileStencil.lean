import TileLinkRadius
import TileLocal
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}
open Schur.Estimate YMCS.TreeQuotient.Wave
variable {G : Field (fine k M)} {e : Site M × Axis} {w : Seeds k}
variable {U : Field M}


def offsets (k : ℕ+) :=
  (Fintype.card (Window (17*k.val+2)):ℝ)+Fintype.card (Window 2)

lemma offsets_nn (k : ℕ+) : 0 ≤ offsets k := by unfold offsets; positivity

theorem compact_error (h : ∀ e, op.d (G e) 1 ≤ a) (p : 0 ≤ a)
    (y : ∀ e, op.d (U e) 1 ≤ a) (f : ample k a ≤ 1/2) :
    ErrorAt U G (166*ample k a*spread k*offsets k) := by
  intro i c
  let m := 17*k.val+2
  let v := translate (n := m) G
  let w := translate (n := 2) (mismatch U G)
  refine local_to_global U G v Prod.snd w Prod.snd (by unfold ample spread; positivity) ?_
  intro x
  let R := patch (faces G) (start k) v Prod.snd x
  let S := patch (mismatch U G) id w Prod.snd x
  have b : 0 ≤ R := patch_nn ..
  have g : 0 ≤ S := patch_nn ..
  have t : Torus.near G (start k x) m (2*(R+S)) := by
    intro l q i j
    have e : 2*R ≤ 2*(R+S) := by linarith
    exact (window_near G (start k) x m l q i j).trans e
  have d : nearLinks (mismatch U G) x (2*(R+S)) := by
    intro l q i
    have e : 2*S ≤ 2*(R+S) := by linarith
    exact (window_bound (mismatch U G) _ id x l q i).trans e
  refine (local_residual h p y f (by positivity : 0 ≤ 2*(R+S)) t d i c).trans_eq ?_
  change _ = _ * (R+S)
  ring

/-- (C0c) on the compact grid for all periods and independent fields. -/
theorem actual_error (k : ℕ+) : Slice.Continuation.LocalError k := by
  have g := linkPrice_pos
  refine ⟨166*ample k linkPrice*spread k*offsets k,1/(2*ample k linkPrice),
    mul_nonneg (by unfold ample spread; positivity) (offsets_nn _),by unfold ample; positivity,?_⟩
  intro M a p s x w h j
  rw [le_div_iff₀ (by unfold ample; positivity)] at s
  have e : ample k (linkPrice*a) ≤ 1/2 := by unfold ample at *; linarith
  have b := compact_error (radius (j.trans (half_le_self p.le))) (by positivity) (radius h) e
  convert b using 1
  unfold ample
  ring

end
end YMCS.Torus.Squares
