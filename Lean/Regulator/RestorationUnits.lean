import UnnormalizedSource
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}



theorem restoration (hb : 0 < β) (he : 0 < ε) (step : β*ε^2 = (l.val:ℝ))
    (R : Space2 l M) :
    let L := Slice.bare l M τ (normalizedAction β A) W U
    let Z := displace l M U R.ofLp
    (ε^2)⁻¹ * (-(L R - L 0 - freeTerm z x)) =
      -(A Z - A U) + (distance l M U W - distance l M Z W)/(τ*ε^2) +
        ‖(z/ε) • vector x‖^2 / 2 := by
  have aux (u v y w b : ℝ) :
      (ε ^ 2)⁻¹ * -(l.val * (u/β) + y/τ - (l.val * (v/β) + w/τ) - z^2*b/2) =
        -(u-v) + (w-y)/(τ*ε^2) + (z/ε)^2*b/2 := by
    rw [← step,div_eq_mul_inv (w-y),_root_.mul_inv_rev]
    field_simp
    ring
  dsimp only
  rw [Slice.bare,Slice.bare,show (0:Space2 l M).ofLp = 0 from rfl,still,
    freeTerm,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact aux _ _ _ _ _

lemma restore_scalar {a b p q : ℝ} {v w r : ℂ} (e : w ≠ 0) (g : ℂ) :
    (c * Complex.exp (-(a:ℂ) + g) * v) * (Real.exp p:ℂ) * r * (Real.exp q:ℂ) =
    c * Complex.exp (-(b:ℂ)) * w *
      (Complex.exp (((-(a-b) + p + q:ℝ):ℂ)) * (v / w * r) * Complex.exp g) := by
  rw [Complex.ofReal_exp,Complex.ofReal_exp,Complex.exp_add]
  simp only [Complex.ofReal_add,Complex.ofReal_sub,neg_sub]
  rw [Complex.exp_add,Complex.exp_add,Complex.exp_sub,Complex.exp_neg,Complex.exp_neg]
  have j := Complex.exp_ne_zero (b:ℂ)
  field_simp

end
end YMCS.Torus.Vacuum.Slice.Continuation
