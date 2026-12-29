import LevelTubeCommon
import ContourRoute
/-!
# Reindex compact angular balls for the scalar comparison
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}

/-- Index a finite nested sequence by successive quarterings of a bookkeeping radius. -/
def indexAt : ℕ → ℝ → ℕ
  | 0, _ => 0
  | d+1, r => if r ≤ 1/4 then indexAt d (4*r) + 1 else 0

lemma index_one (d : ℕ) : indexAt d 1 = 0 := by
  cases d <;> norm_num [indexAt]

lemma index_le (d : ℕ) (r : ℝ) : indexAt d r ≤ d := by
  induction d generalizing r with
  | zero => exact le_rfl
  | succ d ih =>
    rw [indexAt]
    split
    · exact Nat.succ_le_succ (ih _)
    · omega

lemma index_succ (d : ℕ) (r : ℝ) : indexAt d r ≤ indexAt (d+1) r := by
  induction d generalizing r with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    simp only [indexAt]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact le_rfl

lemma index_next (d : ℕ) (y : r ≤ 1) : indexAt (d+1) (r/4) = indexAt d r+1 := by
  rw [indexAt,if_pos (by linarith),mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]

lemma index_end (f : r ≤ 1/4^d) : indexAt d r = d := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih =>
    have k : (4:ℝ)*r ≤ 1/4^d := by
      rw [pow_succ] at f
      rw [le_div_iff₀ (by positivity)] at f ⊢
      linarith
    have z : 1/(4:ℝ)^d ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact one_le_pow₀ (by norm_num)
    rw [indexAt,if_pos (by linarith),ih k]

#print axioms index_next
#print axioms index_end

end YMCS.Level.PureGuard
