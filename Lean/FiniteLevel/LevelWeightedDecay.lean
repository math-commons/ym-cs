import LevelWeightedColumn
/-!
# Choosing accounting constants independently of the physical spectral data
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weighted
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
theorem decay (p : 0 < α) (b : 0 < B) :
    ∃ m a, Decay m m a ∧ 2*a ≤ α ∧ B ≤ constant m (m+m) a 26 := by
  let m := (B⁻¹)^2/2
  have pos : 0 < m := by unfold m; positivity
  obtain ⟨a,d⟩ := decay_exists pos pos
  let x := min a (α/2)
  have e : 0 < x := lt_min d.e (half_pos p)
  have t : 2*x ≤ α := by unfold x; linarith only [min_le_right a (α/2)]
  have k := add_pos pos pos
  have q := low k (le_add_of_nonneg_left pos.le : m ≤ m+m)
  have v : Real.exp (2*x*26) * YMCS.HighForm.Series.rate m (m+m) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by unfold x; linarith only [min_le_left a (α/2)] : 2*x*26 ≤ 2*a*26)) q) d.t
  refine ⟨m,x,⟨pos,pos,e,v⟩,t,?_⟩
  have r : m+m = (B⁻¹)^2 := by unfold m; ring
  rw [YMCS.HighForm.Series.constant,show (Real.sqrt (m+m))⁻¹ = B by
    rw [r,Real.sqrt_sq (by positivity),inv_inv]]
  apply le_mul_of_one_le_right b.le
  exact (one_le_inv₀ (sub_pos.mpr v)).mpr (sub_le_self _ (mul_nonneg (Real.exp_pos _).le q))

#print axioms decay

end Weighted

end YMCS.Level.PureGuard
