import LinkGenerator
/-! The gauge comparison on a real germ gives a differential identity
for every input obtained by the compact minimization. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

open YMCS.Variation Continuation
namespace Infinitesimal
open Assembly.Smoothing
variable {q : Site N → Axis → ℝ} {x : Vars N} (i : AngleSlot N)

lemma spin_zero (q : Site N → Axis → ℝ) (x : Vars N) : spin q (x,0) = x := by
  funext i
  have a := rotate_link q i.1 (x,0)
  simp [rotate,movingFrame,link_regular.2.1] at a
  rw [spin,turn,a]
  exact congrFun (congrFun (inverse_coords (assemble N x)) i.1) i.2

lemma preserved (h : Solved τ N β C F) (q : Site N → Axis → ℝ) :
    ∀ᶠ x in 𝓝 0, ∀ᶠ t in 𝓝 (0:ℝ), value β F (spin q (x,t)) = value β F x := by
  obtain ⟨_,_,_,s,a,c⟩ := data h
  have p : Tendsto (assemble N) (𝓝 0) (𝓝 0) := by
    simpa using (assemble N).continuous.tendsto 0
  have g := (lifting.comp p).eventually (near_small a)
  have d : ∀ᶠ z in 𝓝 (0:Vars N × ℝ), value β F (spin q z) = value β F z.1 := by
    filter_upwards [rotate_near q,(spin_tends q).eventually g,
      (continuous_fst.tendsto (0:Vars N × ℝ)).eventually g] with z r hg k
    change Small s (lift (assemble N (spin q z))) at hg
    rw [r] at hg
    change Small s (lift (assemble N z.1)) at k
    rw [value,value,r,c _ _ k hg]
  change ∀ᶠ z in 𝓝 ((0:Vars N),(0:ℝ)), _ at d
  rw [nhds_prod_eq] at d
  exact d.curry

lemma spin_deriv (q : Site N → Axis → ℝ) :
    ∀ᶠ x in 𝓝 0, HasDerivAt (fun t : ℝ => spin q (x,t)) (generator q x) 0 := by
  have a (j : AngleSlot N) : ∀ᶠ x in 𝓝 0,
      ContDiffAt ℝ ω (turn j.2) (middle j.1 x) := by
    have e : Tendsto (middle j.1) (𝓝 0) (𝓝 0) := by simpa using (middle j.1).continuous.tendsto 0
    exact e.eventually ((turn_reg j.2).eventually (by simp))
  filter_upwards [eventually_all.mpr a] with x e
  apply hasDerivAt_pi.mpr
  intro j
  have d : HasDerivAt (fun t => packet q j.1 (x,t)) (ends q j.1) 0 :=
    (ray_linear (ends q j.1)).const_add (middle j.1 x)
  have z : packet q j.1 (x,0) = middle j.1 x := by simp [packet]
  have r : ContDiffAt ℝ ω (turn j.2) (packet q j.1 (x,0)) := z.symm ▸ e j
  have f := (der r).comp_hasDerivAt 0 d
  rw [z] at f
  exact f

theorem ward (h : Solved τ N β C F) (q : Site N → Axis → ℝ) :
    (fun x => D₁ (value β F) x (generator q x)) =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [preserved h q,spin_deriv q,(analytic h).eventually (by simp)] with x e d s
  have a := der s
  rw [← spin_zero q x] at a
  have g := a.comp_hasDerivAt 0 d
  rw [spin_zero] at g
  exact g.unique ((hasDerivAt_const 0 (value β F x)).congr_of_eventuallyEq e)

end Infinitesimal

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
