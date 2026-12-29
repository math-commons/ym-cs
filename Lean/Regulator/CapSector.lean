import CapMass
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

open Forest (ph ph_mul ph_positive norm_ph ph_log ph_exp align aligned direction Sector)
open scoped ComplexOrder
variable {S₀ γ : ℝ}


open Forest (far)
variable {Z Y : Laws M} {z : LawIndex → ℂ} {G : Laws N} {p : Budget} {ζ : ℂ}

lemma live_integral (e : LiveSector ζ Y S₀) :
    Y.mass/2 - 3/2 * (far M S₀).variation Y ≤ ‖Y.trace‖ := by
  have point (V : Field M) :
      ‖Y.a V‖/2 - 3/2 * (‖Y.a V‖ * (far M S₀).w V) ≤ (ζ*Y.a V).re := by
    by_cases hn : Y.a V = 0
    · simp [hn]
    by_cases j : energy V ≤ S₀
    · have h := e.2 V j hn
      rw [Forest.direction,Complex.div_ofReal_re] at h
      have b := (le_div_iff₀ (norm_pos_iff.mpr hn)).mp h
      linarith only [b,mul_nonneg (norm_nonneg (Y.a V)) ((far M S₀).lo V)]
    have d : (far M S₀).w V = 1 := by
      simp [far,Test.restrict,Set.indicator,Test.sure,lt_of_not_ge j]
    have t := Complex.re_le_norm (-(ζ*Y.a V))
    rw [Complex.neg_re,norm_neg,norm_mul,e.1] at t
    rw [d]
    linarith only [t]
  have i := Y.ia.norm.div_const 2
  have k := ((far M S₀).weight Y.ia.norm).const_mul ((3:ℝ)/2)
  have w := Y.ia.const_mul ζ
  have a := integral_mono (i.sub k) w.re point
  rw [integral_sub' i k,integral_div,integral_const_mul,integral_re w,integral_const_mul] at a
  refine a.trans ((Complex.re_le_norm _).trans_eq ?_)
  rw [norm_mul,e.1,one_mul]
  rfl

theorem cap_exit (j : Grid p G Z Y B₀)
    (w : 1 ≤ B₀) (h : Centered Y B₀ D₃ H₀)
    (q : ∀ V : Field M, D₃ * energy V + H₀ ≤ K)
    (rare : (far M S₀).rare G Y d) :
    (far M S₀).variation Y ≤ G.scale Y * Real.exp (K-d) := by
  have gg := (j.physical.run.pairs j.good).1
  let f := far M S₀
  have e : LocalTilt Y f K 0 (fun _ => 0) := by
    intro V _ a
    have b := h V (Laws.alive gg a)
    rw [abs_mul,abs_of_pos j.large.1] at b
    simp only [zero_mul,add_zero]
    exact (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _) w).trans
      (b.trans (q V)))
  have u (V) : G.normalized Y V * f.w V ≤ G.mixture Y V * f.w V * Real.exp K := by
    simpa only [zero_mul,add_zero] using e.point j.positive gg V
  have x := integral_mono (f.weight (Y.ia.norm.div_const _))
    ((f.weight (G.mixture_integrable Y)).mul_const _) u
  change (∫ V, G.normalized Y V * f.w V ∂prior M) ≤ _ at x
  rw [LocalTilt.normalized,integral_mul_const] at x
  rw [mul_comm (G.scale _)]
  apply (div_le_iff₀ (Laws.scale_pos j.positive _)).mp
  refine x.trans ((mul_le_mul_of_nonneg_right (f.mean_rare rare) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add,sub_eq_add_neg,add_comm]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
