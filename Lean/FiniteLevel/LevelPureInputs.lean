import LevelPureGrowth
/-!
# Pay all exceptional events simultaneously above a fixed observation mesh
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

theorem saving_le (g : Grid D θ k l.val) (hr : 0 < r) {i : ℕ} (h : j ≤ i) :
    saving (betaAt g.scheme i) r ≤ saving (betaAt g.scheme j) r := by
  rw [saving,saving,Real.exp_le_exp]
  exact neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (scale (B:=g.scheme) (l:=l) rfl h)) hr.le) (by norm_num))

theorem uniform_inputs (g : Grid D θ k l.val) (v : π*θ ≤ 1) (hl : 32 ≤ l.val)
    (even : Even k) (h₀ : 4 ≤ g.scheme.H) (hr : 0 < r) :
    ∀ᶠ j : ℕ in atTop, ∀ R, faces R ≤ 648 → ∀ n, 20*n ≤ j →
      let M := site g.scheme R j
      let β := betaAt g.scheme j
      let T := origin l n M β k
      Quiet l (radius l r n) (saving β r) n M β ∧
        outside (radius l r n) T ≤ saving β r * T.mass := by
  obtain ⟨t,f⟩ := eventually_atTop.1 ((root_start even hr).and (root_noise hr))
  filter_upwards [(growing g).eventually (eventually_ge_atTop t)] with j h
  intro R z n hj
  have e : g.scheme.ell = l.val := rfl
  have big (i : ℕ) (p : j ≤ i) := f _ (le_trans h (scale e p))
  constructor
  · apply quiet_grid e
    intro i p
    exact ((big i p).2 _ ((pay_grid g v i).2 R z) _
      (pay_radius g v hl hr i (hj.trans p))).trans (saving_le g hr p)
  dsimp only [origin]
  rw [site_grid e,beta_grid e]
  have p : j ≤ n+j := by omega
  have h := (big (n+j) p).1 _ (even_mesh g h₀ R _) ((pay_grid g v _).2 R z)
    _ (radius_le hl hr n).1 (pay_radius g v hl hr _ (hj.trans p))
  exact h.trans (mul_le_mul_of_nonneg_right (saving_le g hr p)
    (integral_nonneg fun _ => norm_nonneg _))

#print axioms saving_le
#print axioms uniform_inputs

end YMCS.Level.PureGuard
