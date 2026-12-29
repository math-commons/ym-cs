import DeckTheorem
import DoubleSingleSite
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

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


lemma half_volume (m : ℕ+) : count (halved m) = 4*(m.val:ℝ)^3 := by
  have num (A : Shape) : Fintype.card (Site A) = ∏ i, (A i).val := by simp [Site]
  rw [Forest.count,num]
  simp [Axis,Fin.prod_univ_three,halved]
  ring

lemma slot_payment {cost η : ℝ} (hl : 2 ≤ l.val) (p : 0 ≤ cost) (q : 0 < μ)
    (e : μ ≤ η/4) (m : ℕ+) :
    2*(2*Forest.coverBill (fine l (halved m)) cost μ (l.val*m.val) 4) +
      4128*Real.exp (-(η*m.val/4)) ≤
      (16*Forest.coverReserve cost μ 4 + 4128)*Real.exp (-(μ*m.val)) := by
  let x := (l.val:ℝ)*m.val
  have r : (2:ℝ) ≤ l.val := by exact_mod_cast hl
  have u : 1 ≤ (m.val:ℝ) := by exact_mod_cast m.property
  have y : 2*(m.val:ℝ) ≤ x := mul_le_mul_of_nonneg_right r (by positivity)
  have z : 1 ≤ x := by linarith
  have t : 0 < x := zero_lt_one.trans_le z
  have j : 0 ≤ Forest.coverReserve cost μ 4 := by unfold Forest.coverReserve; positivity
  have h : -(μ/2)*x ≤ -(μ*m.val) := by linarith only [mul_le_mul_of_nonneg_left y q.le]
  have k : -(η*m.val/4) ≤ -(μ*m.val) :=
    by linarith only [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) m.val)]
  rw [add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr k) (by norm_num))
  rw [Forest.coverBill,Forest.count_dilation,half_volume,
    show (l.val:ℝ)^3*(4*(m.val:ℝ)^3) = 4*x^3 by unfold x; ring]
  calc
    _ = 16*Forest.coverReserve cost μ 4*Real.exp (-(μ/2)*x)/x := by
      change 2*(2*(Forest.coverReserve cost μ 4*(4*x^3)*Real.exp (-(μ/2)*x)/x^4)) = _
      field_simp
      ring
    _ ≤ 16*Forest.coverReserve cost μ 4*Real.exp (-(μ/2)*x) :=
      div_le_self (by positivity) z
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)

theorem slot_bound {cost η : ℝ}
    (hl : 2 ≤ l.val) (p : 0 ≤ cost) (q : 0 < μ) (e : μ ≤ η/4) (m : ℕ+)
    {a : Double M N} {f : Modes l M → ℝ} {g : Modes l N → ℝ}
    {height : Tall m.val M} {hb : 0 ≤ η}
    (v : M = halved m)
    (z : LocalTests a height η R (2*Forest.coverBill (fine l M) cost μ
      (l.val*m.val) 4) hb f g) :
    SiteBound a R ((16*Forest.coverReserve cost μ 4 + 4128)*Real.exp (-(μ*m.val))) f g := by
  subst M
  exact fun o φ d unit => (z.site o φ d unit).trans (slot_payment hl p q e m)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
