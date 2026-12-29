import LevelWeightedShift
/-!
# Converting displacement angles to the normalized quaternion chart
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology ContDiff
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
open ScoreRows ScoreRows.Propagation Assembly YMCS.SeriesGradient YMCS.ClassicalTail
variable {η y h : ℝ} {R : Dens (fine l M)} {hr : 0 ≤ r}
open Angular

structure Change (y ρ : ℝ) (T : Axis → AbsoluteComposition.Series Axis) : Prop where
  cost : ∀ j, ‖T j‖ ≤ 1
  eval : ∀ v f j, evaluate (unitPoint v f) (T j) = Complex.ofReal (y⁻¹ * Angular.test (ρ • v) j)
  back : ∀ v : Angular.R, (∀ i, |v i| ≤ 1) → curve (Angular.test (ρ • v)) 1 = put (ρ • v)

lemma recover : ∀ᶠ a in 𝓝 (0:Angular.R), curve (Angular.test a) 1 = put a := by
  let N : Shape := fun _ => 1
  let Z := fun a : Angular.R => fun _ : Site N × Axis => put a
  have p : FieldAt Z 0 := fun _ => put_at
  have e : Z 0 = 1 := funext fun _ => put_zero
  exact p.back e |>.mono fun _ h => congrFun h (0,0)

theorem convert_small (y : ℝ) :
    ∃ b, 0 < b ∧ ∀ ρ, 0 < ρ → ρ ≤ b → ∃ T, Change y ρ T := by
  obtain ⟨a,p,d⟩ := Metric.eventually_nhds_iff.mp recover
  have t (j : Axis) : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ T : AbsoluteComposition.Series Axis, ‖T‖ ≤ 1 ∧
      YMCS.LocalTaylor.Realizes (fun v => Complex.ofReal (y⁻¹ * Angular.test v j)) ρ T := by
    have h : ContDiffAt ℝ ω (fun v => Complex.ofReal (y⁻¹ * Angular.test v j)) 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.mul
        (contDiffAt_pi.mp (get_at put_at put_zero) j))
    obtain ⟨R,z,f⟩ := YMCS.LocalTaylor.small_cube h (by simp [Angular.test_zero]) zero_lt_one
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds z),self_mem_nhdsWithin]
      with b hb x using f b (le_of_lt x) hb.le
  obtain ⟨w,g,u⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_all.mpr t))
  refine ⟨min (a/2) (w/2),by positivity,?_⟩
  intro ρ h f
  obtain ⟨i,j⟩ := le_min_iff.mp f
  choose T c e using u (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos h]; linarith : dist ρ 0 < w)
    (show ρ ∈ Set.Ioi (0:ℝ) from h)
  refine ⟨T,c,fun v r k => e k v r,?_⟩
  intro v hv
  apply d
  have n : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => hv i
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos h]
  exact lt_of_le_of_lt (mul_le_of_le_one_right h.le n) (by linarith)

#print axioms convert_small

end Weighted

end YMCS.Level.PureGuard
