import InputFrame

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))


lemma small_fine (ρ η : ℝ) :
    Tendsto (fun z : Variables l M => rawPoint (highField B η ρ z.1 z.2))
      (𝓝 0) (𝓝 1) :=
  raw_tends.comp ((continuous_snd.tendsto _).comp (small_pair B ρ η))

theorem trial_from_input (old : Solved τ (fine l M) β C A) (d : Describes ρ β A G)
    (a : LocalData B P G ρ η) (f : ∀ i, ‖P.angled i‖ ≤ 1) :
    TrialIdentity B P (inherited P.angled G) ρ η := by
  have p := (Schur.history (tower_properties (data old).2.1).1).1
  obtain ⟨v,t,g⟩ := a
  have e := agrees old _ _ (small_fine B ρ η)
    (lifting.comp ((small_field ρ).comp t)) (g.mono (fun _ h => h.2.1))
  have b : ∀ᶠ z in 𝓝 (0:Variables l M), Box z.1 ∧ Box z.2 :=
    ((continuous_fst.tendsto _).eventually boxes).and ((continuous_snd.tendsto _).eventually boxes)
  filter_upwards [b,g,e,t.eventually d,t.eventually boxes] with z hz q he hd hv
  rw [combinedAt,q.2.2,inherited_read P z.1 z.2 G f hz.1 hz.2 (v z) hv q.1,
    add_right_comm,← smul_add,decomposition _ _ hv,hd]
  exact trial_sum B z.1 z.2 p _ he

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
