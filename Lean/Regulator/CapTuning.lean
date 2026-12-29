import CapPayment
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

/-- Fixed terminal grid. The price H for the overlap and the required
tail exponent d are independent of the last inverse coupling. -/
structure RoomAt (p : Budget) (B H K d : ℝ) : Prop where
  outside : Real.exp (-d) ≤ 1/4
  saved : Real.exp (-(p.d*B)) ≤ 1/4
  missing : Real.exp (p.cap B) ≤ Real.exp (-H)/32
  small : Real.exp (K-d) ≤ Real.exp (-H)/32

theorem cap_constants (H K : ℝ) :
    ∃ d > (0:ℝ), Real.exp (-d) ≤ 1/4 ∧ Real.exp (K-d) ≤ Real.exp (-H)/32 := by
  have deep : Tendsto (fun x : ℝ => K-x) atTop atBot :=
    by
      simp_rw [sub_eq_add_neg]
      exact tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
  exact ((eventually_gt_atTop (0:ℝ)).and
    (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and
      ((Real.tendsto_exp_atBot.comp deep).eventually
        (ge_mem_nhds (by positivity : (0:ℝ) < Real.exp (-H)/32))))).exists

variable {D₄ d₃ : ℝ}
theorem tune_cap (M : Shape) (hl : 2 ≤ l.val) (f : 0 < d₃)
    (s : 0 < t₃) (q : 0 ≤ T₃) (u : 0 ≤ D₃) (x : 0 ≤ D₄) (h : 0 ≤ H₀)
    (a₁ : Real.exp (-d) ≤ 1/4) (w : Real.exp (K-d) ≤ Real.exp (-H)/32) :
    ∀ᶠ B in atTop, ∃ p, Tunable p l M D₃ D₄ H₀ t₃ T₃ d₃ B ∧ RoomAt p B H K d := by
  have a : Tendsto (fun B : ℝ => -(d₃ * B)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop f)
  have b : Tendsto (fun B : ℝ => fixedPart D₃ H₀ t₃ - d₃/4*B) atTop atBot :=
    by
      simp_rw [sub_eq_add_neg]
      exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < d₃/4)))
  filter_upwards [tune_stop M hl f s q u x h,
    (Real.tendsto_exp_atBot.comp a).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (Real.tendsto_exp_atBot.comp b).eventually
      (ge_mem_nhds (by positivity : (0:ℝ) < Real.exp (-H)/32))] with B y c e
  obtain ⟨p,k⟩ := y
  refine ⟨p,k,a₁,by rw [k.rare]; exact c,?_,w⟩
  refine le_trans (Real.exp_le_exp.mpr ?_) (show Real.exp (fixedPart D₃ H₀ t₃ - d₃/4*B) ≤ _
    from e)
  rw [Budget.cap,k.constant,k.decay]
  apply sub_le_self
  rw [Budget.fee,k.residual,mul_zero,zero_div,sub_zero]
  exact mul_nonneg (mul_nonneg (div_nonneg p.cost p.ap.le) p.vol) k.large.1.le

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
