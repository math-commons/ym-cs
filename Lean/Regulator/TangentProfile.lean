import ResponseProfile
/-! A coarse pulse lifts to the true first derivative of the selected
section. The unsmoothed part is obtained by undoing its gauge. -/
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

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}
open RootGauge Infinitesimal Assembly.Smoothing
variable {I J : Type} {R : ℝ}
namespace SmoothedStep
variable (Y : I → SmoothedStep l τ r R) (hr : 0 < r) (hR : 0 ≤ R)
    (a b c d : ∀ i, AngleSlot (Y i).s.M) (o : ∀ i, AngleSlot (fine l (Y i).s.M))

lemma pulse_column :
    OnFine (fun i => {siteOf l (Y i).s.M (o i)}) (fun i => unit (o i)) := by
  refine ⟨fun _ => Set.singleton_nonempty _,?_⟩
  intro J k e
  refine ⟨1,1,zero_lt_one,zero_le_one,fun j => ?_⟩
  rw [diam_pair]
  change |Mixed.unit (o (k j)) (e j)| ≤ _
  rw [Mixed.unit,Pi.single_apply]
  split
  · rename_i h
    rw [h,dist_self,mul_zero,exp_zero,one_mul,abs_one]
  · rw [abs_zero]
    positivity

abbrev liftAt (y : SmoothedStep l τ r R) (a : AngleSlot y.s.M) :=
  tangent y.s.B (unit a)

include hr hR in
theorem tangent_column :
    InChart (fun i => {(Y i).mark (a i)}) (fun i => (Y i).liftAt (a i)) := by
  obtain ⟨s,K,d,k,g⟩ := (smoothing_pair Y hr hR a).before.est.uniform
  refine ⟨fun _ => Set.singleton_nonempty _,?_⟩
  intro J y v
  refine ⟨s,max K 1,d,by positivity,fun j => ?_⟩
  rw [diam_pair]
  dsimp only
  rcases e : v j with w|w
  · have h := g (y j) (w.1.val,w.2)
    rw [diam_pair] at h
    unfold raw unrotated at h
    rw [fill,dif_neg w.1.property] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · change |unit (a (y j)) w| ≤ _
    rw [unit,Pi.single_apply]
    split
    · rename_i z
      rw [z,show marks l (Y (y j)).s.M (.inr (a (y j))) = (Y (y j)).mark (a (y j)) from rfl,
        dist_self,mul_zero,exp_zero,mul_one,abs_one]
      exact le_max_right _ _
    · rw [abs_zero]
      positivity

end SmoothedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
