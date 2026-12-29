import AxialTuning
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

def speed (C₂ C₃ : ℝ) := 1 / (1 + 4*C₂ + C₃)

variable {C₂ C₃ : ℝ}

lemma speed_pos (p : 0 ≤ C₂) (d : 0 ≤ C₃) : 0 < speed C₂ C₃ := by
  unfold speed
  positivity

lemma speed_cost (p : 0 ≤ C₂) (d : 0 ≤ C₃) : speed C₂ C₃ * C₃ ≤ 1 := by
  rw [speed,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

lemma speed_disk (l : ℕ+) (u : ℝ) (hu : 0 < u) (d : 0 ≤ C₃) :
    speed (highPrice l u) C₃ ≤ (u/2)^2 := by
  have b : 1 ≤ (l.val:ℝ)^3 := one_le_pow₀ (by exact_mod_cast l.property)
  unfold speed highPrice
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [sq_nonneg u,mul_nonneg (sq_nonneg u) d]

lemma disk_cost (P : Parameters) : (P.u/2)^2 ≤ YMCS.PhysicalRows.factor P.r P.C := by
  have p := P.tp.trans_le P.tu
  have c := zero_lt_one.trans_le P.hc
  have r := P.rp
  have a := (div_le_iff₀ r).mp P.tiny
  have g : P.u ≤ 1/1048576 * P.r := (le_mul_of_one_le_left p.le P.hc).trans a
  rw [YMCS.PhysicalRows.factor,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul a g p.le (by positivity),sq_nonneg P.r]

theorem tune (l : ℕ+) (d : 0 ≤ C₃) (width : T₁.δ ≤ T₁.u) (e : β*T₁.t^2 = 1)
    (hb : 0 < β) (g : 1 ≤ speed (highPrice l T₁.u) C₃ * β) :
    ∃ Q, YMCS.PhysicalRows.Setup T₁ Q (speed (highPrice l T₁.u) C₃ * β) := by
  have u := T₁.tp.trans_le T₁.tu
  have k := speed_disk l _ u d
  refine adjust width ?_ e g (mul_le_mul_of_nonneg_right (k.trans (disk_cost _)) hb.le)
  have j : T₁.t^2 ≤ speed (highPrice l T₁.u) C₃ := by
    rw [← mul_le_mul_iff_right₀ hb,e,mul_comm]
    exact g
  nlinarith [j.trans k]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
