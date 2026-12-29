import LoopStepStopVariation
/-!
# High-variable retuning and the marked spare charge at the physical cap
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Stop
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined
open YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open YMCS.Descent
open ScoreRows.Propagation.Assembly.Moving.Sequence (Level)
open Forest.Fold (roomier)
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k} {γ K : ℝ}

open YMCS.Torus.Cells
open Comparison Comparison.Window
open ScoreRows ScoreRows.Propagation
open ScoreRows.Propagation.Assembly ScoreRows.Propagation.Assembly.Moving
open ScoreRows.Propagation.Assembly.Moving.Sequence
open Forest (Profile)
open Retained Forest.Repeated
open YMCS.AnalyticHistory Conversion

variable {M : Shape} {n i : ℕ} {z : ℕ → Level} {u : Ledger z}
  {H : ℝ} {v : Level} {I J : Laws v.grid} {T : Profile v.grid}

open YMCS.SpectralRows YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {r δ D₁ D₂ θ μ t β c Λ D D₀ J₀ ρ : ℝ} {h : 0 < r}
  {A₀ : Frame.Chart} {w : Level} {U U' : Sub v w}

open YMCS.Vertices
variable {P : Parameters}

theorem retune_high (s : Scale l m₁ H₁) {κ t η : ℝ}
    (r Λ q : ℝ) (a : 0 < κ) (b : 0 < t) (d : 0 < η) :
    ∃ s' : Scale l m₁ H₁, s'.r = s.r ∧ 0 < scaleHigh s' ∧
      scaleHigh s' ≤ κ*t ∧ scaleHigh s' * rootRate l r Λ q / t ≤ η := by
  have e := Moving.rate_pos l r Λ q
  have o := lt_min (mul_pos a b) (div_pos (mul_pos d b) e)
  obtain ⟨s',f,g,y⟩ := retune s o
  obtain ⟨h,u⟩ := le_min_iff.mp y
  exact ⟨s',f,g,h,(div_le_iff₀ b).mpr ((le_div_iff₀ e).mp u)⟩

theorem slot_charge (p m : ℕ) (x : ℝ) (h : m ≤ p) (d : 0 ≤ x) :
    Real.exp (8*m) * (x / Real.exp 8)^p ≤ x^p := by
  rw [div_pow,← Real.exp_nat_mul,mul_comm]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg d _)
  linarith [show (m:ℝ) ≤ p by exact_mod_cast h]

theorem source_slack {m H C : ℝ} {s : Scale l m H}
    (r : TwoFields.Coarse.Ready s C P) :
    (P.C + 1) * P.δ / P.r ≤ 1/4 ∧ P.r = scaleHigh s / Real.exp 8 := by
  refine ⟨?_,r.radius⟩
  have x := r.room
  have y := P.hc
  have e := P.tp.trans_le P.td
  have h := mul_le_mul_of_nonneg_right (by linarith : P.C+1 ≤ 6*P.C) e.le
  rw [← mul_div_assoc,← mul_assoc] at x
  exact (div_le_div_of_nonneg_right h P.rp.le).trans x

end Stop

end Step

#print axioms Step.Stop.retune_high
#print axioms Step.Stop.slot_charge
#print axioms Step.Stop.source_slack

end YMCS.Torus.WilsonLoop.Time
