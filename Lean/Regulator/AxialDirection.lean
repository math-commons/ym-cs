import AxialScope
import PhaseRead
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

lemma real_line (z : ℝ) : ph (Complex.exp (z:ℂ)) = 1 := by
  rw [ph_exp]
  simp

lemma aligned_scalar {z u s : ℂ} (c : z ≠ 0) (v : ℝ)
    (sector : 3/4 ≤ (ph u).re) (small : ‖s‖ ≤ 1/4) :
    1/2 ≤ (conj (ph z) * ph (z * Complex.exp (-(v:ℂ) + s) * u)).re := by
  have j : conj (ph z) * ph z = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_ph c]
    norm_num
  have v₀ : ph (Complex.exp (-(v:ℂ))) = 1 := by simpa using real_line (-v)
  rw [Complex.exp_add,ph_mul,ph_mul,ph_mul,v₀,one_mul,← mul_assoc,← mul_assoc,j,one_mul]
  have e : u ≠ 0 := by
    rintro rfl
    norm_num [ph] at sector
  have d := ph_log s 0
  have e₀ : ph 1 = 1 := by simp [ph]
  rw [Complex.exp_zero,e₀,Complex.zero_im,sub_zero] at d
  have a : ‖ph u - ph (Complex.exp s)*ph u‖ ≤ 1/4 := by
    rw [← one_sub_mul,norm_mul,norm_ph e,mul_one,norm_sub_rev]
    exact d.trans ((Complex.abs_im_le_norm _).trans small)
  have g := (Complex.re_le_norm _).trans a
  rw [Complex.sub_re] at g
  linarith only [sector,g]

lemma direction_eq {Y : Laws M} (ζ : ℂ) (V : Field M) :
    direction ζ Y V = ζ * ph (Y.a V) := by rw [Forest.direction,ph,mul_div_assoc]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
