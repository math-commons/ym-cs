import MismatchTrial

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

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

variable (ht : 0 < τ)

variable {κ E₀ : ℝ}
namespace TrialInput

variable {a : ℝ}

def Represents (B : Branch l M β τ A) (η b : ℝ) (U : Joint l M) :=
  ∀ u x, Box u → Box x → SeriesGradient.total U (argument u x) = (penalty B b η u x:ℂ)

lemma reaches_second (η b : ℝ) :
    ∃ q : ℂ, Tendsto (fun t : ℝ => (penalty B b η (t • u) (t • x) : ℂ)/(t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 q) := by
  let X := highField B η b u x
  let V := atField b u
  have y := filled_jet (g := fun t : ℝ => t • X) (zero_smul _ X) (ray_linear X)
  have k := lift_jet (x := fun t : ℝ => t • V) (zero_smul _ V) (ray_linear V)
  have v := (mismatch y k).const_mul ((b^2)⁻¹/τ/2)
  refine ⟨_,((Complex.continuous_ofReal.tendsto _).comp v).congr' ?_⟩
  refine Eventually.of_forall fun t => ?_
  have z := view_ray B u x (η := η) (b := b) t
  have d : highField B η b (t • u) (t • x) = t • X := congrArg Prod.snd z
  have f : atField b (t • u) = t • V := congrArg Prod.fst z
  simp only [Function.comp_apply,penalty,d,f,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_mul]
  ring

theorem cut_at_two (d : Represents B η b U) (hu : Box u) (hx : Box x) :
    SeriesGradient.total (fun j => fromDegree 2 (U j)) (argument u x) =
      (penalty B b η u x:ℂ) := by
  obtain ⟨q,t⟩ := reaches_second B u x η b
  have y : Tendsto (fun t : ℝ => SeriesGradient.total U (t • argument u x)/(t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 q) := by
    refine t.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((line_tends u).eventually boxes),
      mem_nhdsWithin_of_mem_nhds ((line_tends x).eventually boxes)] with t w₁ w₂
    rw [← argument_scale,d _ _ w₁ w₂]
  have g := box_arg u x hu hx
  rw [← d _ _ hu hx,Jet.read_head U _ g y,← Jet.read_leading U _ g y]
  simp only [SeriesGradient.total,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [split_off (U i) 2,sum_read g]

def adjustedValue (ρ : ℝ) : Joint l M := fun y => energyAt ρ (fromDegree 2 (U y))

include s e in
theorem scale_cost (v : jointPays hr K U) : jointPays hr K (adjustedValue U ρ) := by
  intro y
  have p := price_at s e (w (marks l M) hr {Slice.corner l M y}) (U y) 0
  rw [pow_zero,one_mul] at p
  exact p.trans (v y)

include s e in
theorem rescale_input (d : Represents B η b U) :
    Represents B η (ρ*b) (adjustedValue U ρ) := by
  intro u x hu hx
  have z : |ρ| ≤ 1 := by rwa [abs_of_pos s]
  rw [penalty_scale,← cut_at_two B U _ _ d (Degrees.inside _ hu z) (Degrees.inside _ hx z),
    argument_scale]
  simp only [SeriesGradient.total,adjustedValue,energyAt,smul_sum,
    radial_real s e _ _ (box_arg u x hu hx)]

end TrialInput
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
