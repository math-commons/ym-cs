import LevelTentAgree
/-!
# Adaptive bound for the anchored part of the actual physical logarithm
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
lemma row {v : Space M} (ag : ∀ x, Agrees (G x) ρ J)
    (price : pays ht.le K G) (hy : 0 < ρ) (inside : h ≤ ρ) (z₀ : Radius ρ h r)
    (wide : ∀ i, 4*n ≤ (M i).val) (hv : ‖v‖ ≤ h) (x : Site M) :
    sample (G x) ρ v - sample (G x) ρ 0 ≤
      (2/ρ)^2 * bound (t/12) r n (charge (lift v) x (t/12)) * K + J := by
  have ha : 0 < t/12 := by positivity
  obtain ⟨g,hg,pointwise⟩ := adapted ha z₀.pos (z₀.inSmall hv) x wide
  rw [show 12*(t/12) = t by ring] at pointwise
  have eb := target_nn ha (charge_nn (lift v) x (t/12)) r n
  exact Agrees.estimate (g:=g) (ht:=ht) (ag x) z₀ hy (hv.trans inside) rfl hg
    (mul_nonneg (by positivity) eb) (price x) pointwise

theorem rows {v : Space M} (ag : ∀ x, Agrees (G x) ρ J)
    (price : pays ht.le K G) (hy : 0 < ρ) (inside : h ≤ ρ) (z₀ : Radius ρ h r)
    (wide : ∀ i, 4*n ≤ (M i).val) (hv : ‖v‖ ≤ h) :
    (chartSum ρ G v).re - (chartSum ρ G 0).re ≤
      (2/ρ)^2 * (∑ x, bound (t/12) r n (charge (lift v) x (t/12))) * K +
        Forest.count M * J := by
  have e := sum_le_sum (s:=univ) (fun x _ => row (ht:=ht) ag price hy inside z₀ wide hv x)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,sum_const,
    nsmul_eq_mul,card_univ] at e
  simp only [chartSum,SeriesGradient.total,Complex.re_sum]
  exact e

#print axioms row
#print axioms rows

end Tent

end YMCS.Level.PureGuard
