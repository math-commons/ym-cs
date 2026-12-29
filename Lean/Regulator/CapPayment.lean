import CapSector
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

/-- A bounded price at the terminal grid. -/
def Paid (G : Laws N) (Y : Laws M) (H : ℝ) :=
  0 < ‖G.trace‖ ∧ Y.mass/4 ≤ ‖G.trace‖ ∧ ‖G.trace‖ ≤ 2*Y.mass ∧
  Real.log (G.scale Y/‖G.trace‖) ≤ Real.log 8 + H

theorem paid (j : Grid p G Z Y B₀)
    (h : Relative Y H S₀ z) (u : Y.loss 1 = delta z) (live : LiveSector ζ Y S₀)
    (w : 1 ≤ B₀) (e : Centered Y B₀ D₃ H₀)
    (q : ∀ V : Field M, D₃ * energy V + H₀ ≤ K)
    (rare : (far M S₀).rare G Y d) (a : Real.exp (-d) ≤ 1/4)
    (b : Real.exp (-(p.d*B₀)) ≤ 1/4)
    (d₁ : Real.exp (p.cap B₀) ≤ Real.exp (-H)/32)
    (d₂ : Real.exp (K-d) ≤ Real.exp (-H)/32) :
    Paid G Y H := by
  have f := relative_floor j h u b rare a
  have s := Laws.scale_pos j.positive Y
  have l := live_integral live
  have r := (cap_exit j w e q rare).trans (mul_le_mul_of_nonneg_left d₂ s.le)
  have y := j.discrepancy.trans (mul_le_mul_of_nonneg_left d₁ s.le)
  have x : Z.trace = G.trace := j.physical.run.totals.1
  have a₀ := norm_sub_norm_le Y.trace Z.trace
  rw [norm_sub_rev] at a₀
  have b₀ := norm_sub_norm_le Z.trace Y.trace
  have n := Laws.diff_trace Z Y
  have p₀ : Y.mass/4 ≤ ‖G.trace‖ := by
    rw [← x]
    linarith only [f,l,r,y,a₀,n,(norm_nonneg _).trans Y.le_mass]
  have p₁ : ‖G.trace‖ ≤ 2*Y.mass := by
    rw [← x]
    linarith only [f,y,b₀,n,Y.le_mass,norm_nonneg Y.trace]
  have low : G.scale Y * Real.exp (-H) / 8 ≤ ‖G.trace‖ := by linarith only [f,p₀]
  have z₀ : 0 < ‖G.trace‖ := lt_of_lt_of_le (by positivity) low
  refine ⟨z₀,p₀,p₁,?_⟩
  have t := Real.log_le_log (by positivity) low
  rw [Real.log_div (mul_pos s (Real.exp_pos _)).ne' (by norm_num),
    Real.log_mul s.ne' (Real.exp_pos _).ne',Real.log_exp] at t
  rw [Real.log_div s.ne' z₀.ne']
  linarith only [t]

theorem bound_energy (M : Shape) (D H : ℝ) :
    ∃ L, ∀ V : Field M, D*energy V + H ≤ L := by
  have h : Continuous (fun V : Field M => D*energy V + H) :=
    (continuous_const.mul energy_continuous).add continuous_const
  obtain ⟨L,z⟩ := isCompact_univ.bddAbove_image h.continuousOn
  exact ⟨L,fun V => z (Set.mem_image_of_mem _ (Set.mem_univ _))⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
