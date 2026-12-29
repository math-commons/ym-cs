import AxialCap
import AxialDirection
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

lemma cap_read {Y : Laws (z₀ i).grid}
    (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (f : Expanded t a d k i (z₀ i) (book.rows i) (book.scalar i) Y)
    (res : Reserve t a b c r s₂ ε) (ha : a ≤ 1)
    (cap : Cap (z₀ i).grid k T₀ r t s₂.r S₀)
    {V : Field (z₀ i).grid} (v : Small r V) (j : energy V ≤ S₀) :
    1/2 ≤ (conj (ph (book.scalar i .signed))*ph (Y.a V)).re := by
  obtain ⟨u,e⟩ := res.room.field (small_mono v (by linarith only [res.room.width]))
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  have z := (f .signed).2.2 _ u
  rw [← e] at z
  simp only [Forest.component,leftLevel,rightLevel,detPair,det_zero,mul_one] at z
  rw [z]
  exact aligned_scalar (f .signed).2.1 _ (cap.det V j)
    (cap.row res.room ha (prices.1 i hi .signed) v j)

lemma bare_sector {Y : Laws M} (w : Y = Laws.start M β k)
    (cap : Cap M k T₀ r t μ S₀) : Forest.Sector 1 Y S₀ := by
  refine ⟨norm_one,fun V h => ?_⟩
  rw [direction_eq,w,one_mul]
  change 1/2 ≤ (ph (density β k V)).re
  have g : 0 < (gauge β V:ℂ) := Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩
  rw [density,ph_mul,ph_positive g,one_mul]
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ 3/4) (cap.det V h)

theorem sector (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (res : Reserve t a b c r s₂ ε) (ha : a ≤ 1) (reg : J₁.Regular)
    (loc : Localized t a b d k book i v J₁)
    (cap : Cap v.grid k T₀ r t s₂.r S₀)
    (pos : ∀ V, energy V ≤ S₀ → J₁.e V ≠ 0) :
    ∃ ζ, Forest.Sector ζ J₁ S₀ := by
  rcases loc with ⟨_,e⟩|⟨supp,Y,g,_,tag⟩
  · exact ⟨1,bare_sector e cap⟩
  obtain ⟨y,h,f⟩ := tag
  have e : v = z₀ i := congrArg Sigma.fst h
  subst v
  have t₁ : y = book.rows i := eq_of_heq (Sigma.mk.inj h).2
  subst y
  refine ⟨conj (ph (book.scalar i .signed)),by rw [RCLike.norm_conj,norm_ph (f .signed).2.1],
    fun V p => ?_⟩
  obtain ⟨g₀,v⟩ := enter_iff.mp (supp V (Or.inr (pos V p)))
  have y₀ : J₁.a (rotate g₀ V) = Y.a (rotate g₀ V) := g _ v .signed
  rw [direction_eq,← reg.a.inv g₀ V,y₀]
  exact cap_read prices hi f res ha cap (res.patch v) ((energy_rotated _ _).trans_le p)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
