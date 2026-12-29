import CapSupport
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


/-- A common upper comparison on the part of the cap that is reached.
The dependence on the extensive scalar is kept explicit. -/
def Relative (Y : Laws M) (H S : ℝ) (z : LawIndex → ℂ) :=
  ∀ V, energy V ≤ S → ∀ i,
    ‖component Y i V‖ ≤
      Real.exp (H+(z i).re-(z .signed).re) * ‖Y.a V‖

lemma det_prices {V : Field M} (h : |Real.log ‖determinant k V‖| ≤ H) (i : LawIndex) :
    Real.log ‖detPair (leftLevel k i) (rightLevel k i) V‖ ≤
      Real.log ‖detPair (leftLevel k .signed) (rightLevel k .signed) V‖ + H := by
  have v := abs_le.mp h
  have q : 0 ≤ H := (abs_nonneg _).trans h
  cases i
  · exact le_add_of_nonneg_right q
  · simp only [leftLevel,rightLevel,detPair,det_zero,mul_one,norm_one,Real.log_one]
    linarith
  · simp only [leftLevel,rightLevel,detPair,det_zero,mul_one,det_negative,norm_mul,
      RCLike.norm_conj]
    rw [← sq,Real.log_pow]
    norm_num
    linarith

lemma compare_component {Y : Laws M} {V : Field M} {f A : ℝ} {z x : LawIndex → ℂ}
    (hf : 0 < f) (h : |Real.log ‖determinant k V‖| ≤ H)
    (u : ∀ i, ‖x i‖ ≤ 1/4)
    (a : ∀ i, component Y i V ≠ 0)
    (w : ∀ i, component Y i V =
      (f:ℂ)*Complex.exp (z i) * Complex.exp (-(A:ℂ) + x i) *
        detPair (leftLevel k i) (rightLevel k i) V) (i : LawIndex) :
    ‖component Y i V‖ ≤ Real.exp ((H+1)+(z i).re-(z .signed).re) * ‖Y.a V‖ := by
  have p (j) : Real.log ‖component Y j V‖ =
      Real.log f + (z j).re - A + (x j).re +
        Real.log ‖detPair (leftLevel k j) (rightLevel k j) V‖ := by
    rw [w]
    exact common_log hf (by rw [← w]; exact a _)
  change _ ≤ _ * ‖component Y .signed V‖
  have s := norm_pos_iff.mpr (a .signed)
  rw [← Real.log_le_log_iff (norm_pos_iff.mpr (a i)) (mul_pos (Real.exp_pos _) s),
    Real.log_mul (Real.exp_pos _).ne' s.ne',Real.log_exp,p,p]
  linarith only [det_prices h i,(Complex.re_le_norm _).trans (u i),
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (u .signed))).1]

lemma bare_relative (cap : Cap M k T₀ r t μ S₀)
    (h : ∀ V : Field M, energy V ≤ S₀ → |Real.log ‖determinant k V‖| ≤ H)
    (β : ℝ) :
    Relative (Laws.start M β k) (H+1) S₀ 0 := by
  intro V w i
  have nz : determinant k V ≠ 0 := by
    intro b
    have y := cap.det V w
    norm_num [ph,b] at y
  apply compare_component (f := gauge β V) (A := 0) (x := 0) (gauge_pos _ _) (h V w)
    (by norm_num)
  · intro j
    rw [initial_product]
    have p := (gauge_pos β V).ne'
    cases j <;> simp [detPair,leftLevel,rightLevel,det_zero,det_negative,nz,p]
  · intro j
    simp [initial_product]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
