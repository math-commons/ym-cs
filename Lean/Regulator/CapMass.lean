import CapRead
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
variable {Z Y : Laws M} {z : LawIndex → ℂ} {G : Laws N} {p : Budget}

lemma cap_means (h : Relative Y H S₀ z) :
    (far M S₀).rest.pure Y ≤
        Real.exp (H + (z .empty).re - (z .signed).re) * Y.mass ∧
    (far M S₀).rest.doubled Y ≤
        Real.exp (H + (z .paired).re - (z .signed).re) * Y.mass := by
  let f := (far M S₀).rest
  have r (V : Field M) (j : LawIndex) :
      ‖component Y j V‖ * f.w V ≤
        Real.exp (H + (z j).re - (z .signed).re) * ‖Y.a V‖ := by
    by_cases e : energy V ≤ S₀
    · exact (mul_le_of_le_one_right (norm_nonneg _) (f.hi _)).trans (h V e j)
    have hf : f.w V = 0 := by
      simp [f,Test.rest,far,Test.restrict,Set.indicator,Test.sure,lt_of_not_ge e]
    rw [hf,mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  constructor
  · rw [Laws.mass,← integral_const_mul]
    apply integral_mono (f.weight Y.ie) (Y.ia.norm.const_mul _)
    intro V
    refine le_trans ?_ (r V .empty)
    change Y.e V * f.w V ≤ ‖(Y.e V:ℂ)‖ * f.w V
    rw [Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (Real.le_norm_self _) (f.lo V)
  · rw [Laws.mass,← integral_const_mul]
    apply integral_mono (f.weight Y.ip) (Y.ia.norm.const_mul _)
    intro V
    refine le_trans ?_ (r V .paired)
    change Y.p V * f.w V ≤ ‖(Y.p V:ℂ)‖ * f.w V
    rw [Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (Real.le_norm_self _) (f.lo V)

lemma positive_floor {E P A b : ℝ} (x : 0 ≤ A) (e : 0 < E) (f : 0 < P)
    (w : E ≤ 2*(Real.exp (H+(z .empty).re-(z .signed).re)*A))
    (r : P ≤ 2*(Real.exp (H+(z .paired).re-(z .signed).re)*A))
    (h : b = delta z) :
    (Real.exp b * Real.sqrt (E*P)) * Real.exp (-H) / 2 ≤ A := by
  have v := Real.sqrt_le_sqrt (mul_le_mul w r f.le (e.le.trans w))
  rw [show 2 * (Real.exp (H+(z .empty).re-(z .signed).re)*A) *
        (2 * (Real.exp (H+(z .paired).re-(z .signed).re)*A)) =
        (2 * A * Real.exp (H-b))^2 by
          rw [mul_pow,sq (Real.exp _),← Real.exp_add,← two_mul,h,delta]
          rw [show 2 * (H - ((z .signed).re - ((z .empty).re + (z .paired).re) / 2)) =
            (H+(z .empty).re-(z .signed).re) + (H+(z .paired).re-(z .signed).re) by ring]
          rw [Real.exp_add]
          ring,Real.sqrt_sq (by positivity)] at v
  calc
    _ ≤ (Real.exp b * (2*A*Real.exp (H-b))) * Real.exp (-H) / 2 := by gcongr
    _ = A := by
      rw [show Real.exp b * (2*A*Real.exp (H-b)) * Real.exp (-H) =
        2*A*(Real.exp b*Real.exp (H-b)*Real.exp (-H)) by ring,← Real.exp_add,← Real.exp_add]
      ring_nf
      simp

lemma relative_floor (g : Grid p G Z Y B₀)
    (h : Relative Y H S₀ z) (u : Y.loss 1 = delta z)
    (q : Real.exp (-(p.d*B₀)) ≤ 1/4)
    (r : (far M S₀).rare G Y d) (s : Real.exp (-d) ≤ 1/4) :
    G.scale Y * Real.exp (-H) / 2 ≤ Y.mass := by
  obtain ⟨a,b⟩ := cap_means h
  rw [Test.rest_pure] at a
  rw [Test.rest_pair] at b
  apply positive_floor ((norm_nonneg _).trans (Laws.le_mass Y)) g.positive.1 g.positive.2 _ _ u
  · linarith only [a,(div_le_iff₀ g.positive.1).mp (r.1.trans s),
      (div_le_iff₀ g.positive.1).mp (g.saved.1.trans q)]
  · linarith only [b,(div_le_iff₀ g.positive.2).mp (r.2.trans s),
      (div_le_iff₀ g.positive.2).mp (g.saved.2.trans q)]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
