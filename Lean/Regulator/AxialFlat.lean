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

/-- On each fixed shape the determinant has a positive real phase
at every flat field, so one common energy threshold suffices. -/
lemma det_cap (M : Shape) (k : ℤ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : Field M, energy V ≤ δ →
      3/4 ≤ (ph (determinant k V)).re := by
  let f (_ : Unit) (V : Field M) := 2 * ph (determinant k V) - 1
  have a (V) (e : energy V = 0) (i) : 3/4 ≤ (f i V).re := by
    rw [show f i V = 1 by simp [f,ph_positive (WilsonFlat.phase e k)]; ring]
    norm_num
  have b (V : Field M) (e : energy V = 0) :
      ∀ᶠ U in 𝓝 V, ∀ i, ‖f i U - f i V‖ ≤ 1/4 := by
    refine eventually_all.mpr fun i => ?_
    have g := determinant_continuous (N := M) k
    have u : (‖determinant k V‖:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (WilsonFlat.phase e k).ne')
    have t : ContinuousAt (f i) V := by
      unfold f ph
      fun_prop (disch := exact u)
    exact (t.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/4))).mono
      fun U h => le_of_lt (by simpa [Metric.mem_ball,dist_eq_norm] using h)
  obtain ⟨δ,p,y⟩ := YMCS.FlatCap.uniform energy_continuous energy_nonneg a b
  refine ⟨δ,p,fun V h => ?_⟩
  have g := y V h ()
  norm_num [f,Complex.mul_re] at g
  linarith

lemma face_small {V : Field M} (v : 2 * energy V ≤ r) : Forest.flat r V := by
  intro x i j
  have k : Forest.allFaces V (x,i,j) ≤ ∑ y, Forest.allFaces V y :=
    single_le_sum (f := Forest.allFaces V) (fun y _ => Forest.db _) (mem_univ _)
  refine k.trans ?_
  have a : (∑ y, Forest.allFaces V y) = 2 * energy V := by
    simp only [Fintype.sum_prod_type,Forest.allFaces,Forest.twice,← mul_sum]
    rfl
  exact a.trans_le v

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
