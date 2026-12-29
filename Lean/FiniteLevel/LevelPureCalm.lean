import LevelPureUniform
/-!
# Uniform thermal budgets for all five shapes, meshes and prefixes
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

def Calm (B : Schedule) (x σ : ℝ) :=
  ∀ R, faces R ≤ 648 → ∀ j,
    (Noise.law (site B R j) (betaAt B j)).real (failure (site B R j) x) ≤ rate B σ j

theorem calm {c : ℝ} (hx : 0 < x) (v : 16*σ ≤ x)
    (b : π*θ ≤ 1) (z : π*θ ≤ SiteCut.Positive.allowance c) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid D θ k l.val, Calm g.scheme x σ := by
  filter_upwards [Noise.thermal (A:=D) (m:=l.val) hx b z] with k h
  intro g R f j
  refine (h g R f j).trans ?_
  rw [rate,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left v (positive g.scheme j).le]

theorem rate_mono (e : B.ell = l.val) (hs : 0 < σ) {i : ℕ} (h : j ≤ i) :
    rate B σ i ≤ rate B σ j := by
  rw [rate,rate,Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (scale e h) hs.le) (by norm_num))

theorem enlarge (f : Ready g (x/2) σ) (h : x ≤ s) : Ready g (s/2) σ := by
  refine ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,?_⟩
  intro R b j S m u
  refine f.2.2.2.2 R b j S m (fun U a => u (fun e => (a e).trans ?_))
  linarith only [h]

theorem annulus_le (a r : ℝ) (I : Laws M) : annulus a r I ≤ outside r I := by
  rw [outside_eq]
  refine integral_mono (I.ia.norm.indicator ((borel _ _).diff (borel _ _)))
    (I.ia.norm.indicator (MeasurableSet.univ.diff (borel _ r))) ?_
  exact Set.indicator_le_indicator_of_subset
    (fun _ h => ⟨Set.mem_univ _,h.2⟩) (fun _ => norm_nonneg _)

#print axioms calm
#print axioms rate_mono
#print axioms enlarge
#print axioms annulus_le

end YMCS.Level.PureGuard
