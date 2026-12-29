import LevelPureFixed
/-!
# Realize the large-period threshold and noise bounds on every mesh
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

theorem high (m : ℕ) (h : 0 < D) (v : 0 < θ) :
    ∀ᶠ k : ℕ in atTop, m ≤ height D θ k := by
  have z : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [z.eventually (eventually_ge_atTop ((m:ℝ)*(2*θ)/D))] with k a
  have t : (m:ℝ) ≤ Level.u D k / (2*θ) :=
    (le_div_iff₀ (by positivity)).mpr ((div_le_iff₀' h).mp a)
  have e : m ≤ ⌈Level.u D k / (2*θ)⌉₊ := by exact_mod_cast t.trans (Nat.le_ceil _)
  exact e.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem tall_site (h : m ≤ B.H) (R : Shape3) (j : ℕ) : Tall m (site B R j) := by
  have f : m ≤ B.count j := h.trans (Nat.le_mul_of_pos_right _ (pow_pos
    (lt_trans Nat.zero_lt_one B.grows) _))
  have a (n : ℕ) : m ≤ (B.side j n).val := f.trans (Nat.le_mul_of_pos_left _
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
  intro i
  fin_cases i <;> exact a _

theorem positive (B : Schedule) (j : ℕ) : 0 < betaAt B j := by
  unfold betaAt beta
  have := B.spacing_pos j
  positivity

theorem scale (e : B.ell = l.val) {j i : ℕ} (h : j ≤ i) : betaAt B j ≤ betaAt B i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← beta_grid e]
  exact le_mul_of_one_le_left (positive B j).le
    (one_le_pow₀ (by exact_mod_cast l.prop : (1:ℝ) ≤ l.val))

theorem quiet_grid {y : ℝ} (e : B.ell = l.val)
    (f : ∀ i, j ≤ i → (Noise.law (site B R i) (betaAt B i)).real
      (failure (site B R i) x) ≤ y) (n : ℕ) :
    Quiet l x y n (site B R j) (betaAt B j) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    rw [Quiet,fine_beta e,fine_site e]
    exact ⟨f j le_rfl,ih (fun i h => f i (by omega))⟩

#print axioms high
#print axioms tall_site
#print axioms positive
#print axioms scale
#print axioms quiet_grid

end YMCS.Level.PureGuard
