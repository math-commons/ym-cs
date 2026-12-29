import AxialInner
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

/-- The centered real loss estimate holds wherever the signed density
is nonzero. The period error is displayed separately. -/
def Energy (C₃ r t μ : ℝ) : RecordTest :=
  fun _ v J => ∀ R, roomier v.grid R → Centered J v.coupling
    (Forest.Fold.responseCost C₃ r (t/2) μ) (Forest.Fold.surcharge C₃ r (t/2) μ v.grid R)

lemma record_energy (p : 0 ≤ C₃) (w : 0 < v.coupling)
    (prices : book.Balanced s₂ t L₀ T₀ n) (π : Priced book s₂.disk.data.pos t C₂ C₃ n)
    (res : Reserve t a b c r s₂ ε) (ad : a < d) (hd : d < 1) (hi : i ≤ n)
    (reg : J₁.Regular) (loc : Localized t a b d k book i v J₁) :
    Energy C₃ r t s₂.r i v J₁ := by
  intro R u
  have hr := s₂.disk.data.pos
  rcases loc with ⟨_,e⟩|⟨supp,Y,g,good,tag⟩
  · rw [e]
    intro V j
    rw [Laws.zero_loss _ _ j,Laws.zero_loss _ _ (Laws.nonzero ..),sub_self,mul_zero,abs_zero]
    exact add_nonneg (mul_nonneg (Forest.Fold.price_nn p _ _ hr) (energy_nonneg _))
      (Forest.Fold.residual_nn p _ _ _ _ _)
  obtain ⟨y,h,f⟩ := tag
  have e : v = z₀ i := congrArg Sigma.fst h
  subst v
  have t₁ : y = book.rows i := eq_of_heq (Sigma.mk.inj h).2
  subst y
  obtain ⟨_,X,_,_,_,x⟩ := π
  obtain ⟨x₀,x₁⟩ := x i hi
  have bp := res.live.trans res.strict
  have pa := bp.le.trans res.stays
  have m (z) (j : ‖z‖ ≤ a) :
      Y.loss (expPoint (2*(t/2)) z) - Y.loss 1 = (sumAt (X i) z).re := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (centered_loss prices hi f ad good pa z j).trans (x₁ z (j.trans_lt (ad.trans hd)))
  intro V l
  obtain ⟨g₀,v⟩ := enter_iff.mp (supp V (Or.inl l.1))
  have h₀ : (1:Field (z₀ i).grid) ∈ patch _ t b :=
    ⟨0,by simpa using bp.le,exp_zero _⟩
  rw [← Forest.Fold.rotate_loss reg g₀ V,agree_loss g v,agree_loss g h₀,← energy_rotated g₀ V]
  exact Forest.Fold.centered_patch res.room w (ad.trans hd).le p x₀ m (res.patch v) u

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
