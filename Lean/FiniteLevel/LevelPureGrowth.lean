import LevelPureDecay
import LevelPureExplicit
/-!
# The stopping grid can pay for a number of steps linear in the refinement index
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

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

variable {k j n m : ℕ} {D θ σ x : ℝ} {g : Grid D θ k l.val} {R : Shape3} {B : Schedule}
open SiteCut (Place)

theorem growing (g : Grid D θ k l.val) :
    Tendsto (betaAt g.scheme) atTop atTop := by
  have h : (1:ℝ) < l.val := by exact_mod_cast g.dil
  have e : betaAt g.scheme = fun j => (l.val:ℝ)^j * betaAt g.scheme 0 := by
    funext j
    simpa only [Nat.add_zero] using (beta_grid (B:=g.scheme) (l:=l) rfl 0 j).symm
  rw [e]
  exact (tendsto_pow_atTop_atTop_of_one_lt h).atTop_mul_const (positive _ _)

theorem pay_grid (g : Grid D θ k l.val) (v : π*θ ≤ 1) (i : ℕ) :
    (l.val:ℝ)^i ≤ betaAt g.scheme i ∧
    ∀ R, faces R ≤ 648 → (Fintype.card (Place (site g.scheme R i)):ℝ) ≤
      648*(betaAt g.scheme i)^3 := by
  have p : (k:ℝ) * (l.val:ℝ)^i ≤ betaAt g.scheme i :=
    (fraction g i).trans (mul_le_of_le_one_left (positive _ _).le v)
  have a : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from le_trans (by decide) g.level)
  refine ⟨(le_mul_of_one_le_left (by positivity) a).trans p,?_⟩
  intro R h
  rw [face_count]
  have y := (count_bound g.scheme i g.volume).trans p
  exact mul_le_mul h (pow_le_pow_left₀ (by positivity) y _) (by positivity) (by norm_num)

theorem pay_radius (g : Grid D θ k l.val) (v : π*θ ≤ 1) (hl : 32 ≤ l.val)
    (hr : 0 < r) (i : ℕ) (h : 20*n ≤ i) :
    √(betaAt g.scheme i)*r ≤ betaAt g.scheme i * radius l r n := by
  refine radius_price hl hr (positive _ _) ?_
  apply (Real.le_sqrt (by positivity) (positive _ _).le).mpr
  rw [← pow_mul,← pow_mul,show 10*(n*2)=20*n by omega]
  exact (pow_le_pow_right₀ (show (1:ℝ) ≤ l.val by exact_mod_cast l.prop) h).trans
    (pay_grid g v i).1

#print axioms growing
#print axioms pay_grid
#print axioms pay_radius

end YMCS.Level.PureGuard
