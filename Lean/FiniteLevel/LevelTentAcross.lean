import LevelTentJoin
/-!
# Local plaquette bound for the change of a transport on consecutive endpoints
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
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
def Within (f : Box) (m j : ℕ) := (∀ i, m ≤ f i + j) ∧ (∀ i, f i ≤ m+j)

theorem Next.across (z₀ : Next f f₀ i₀) (v₀ : Within f m j) (v₁ : Within f₀ m j)
    (he : 0 ≤ ε) (nb : Torus.near V x (6*j+3) ε) :
    op.d (carryTo V x m f * V (select x m f,i₀)) (carryTo V x m f₀) ≤
      (6*(j:ℝ)+1)^2 * ε := by
  let p₀ := trek m f ++ [(i₀,false)]
  have eq : (links V).endAt x p₀ = (links V).endAt x (trek m f₀) := by
    rw [trek_end,z₀.endAt,← trek_end V]
    simp [p₀,Links.endAt,Torus.step,Torus.links,add_assoc]
  have hl : p₀.length + (trek m f₀).length ≤ 6*j + 1 := by
    have := trek_len f m j v₀.1 v₀.2
    have := trek_len f₀ m j v₁.1 v₁.2
    simp only [p₀,List.length_append,List.length_singleton]
    omega
  have lb := local_squares V x (p₀.length + (trek m f₀).length) (ε:=ε)
    (fun w hw => nb w (by omega))
  have b₁ := (links V).across op x p₀ (trek m f₀) he eq (z₀.closed V m) lb
  have hb : (p₀.length:ℝ) + (trek m f₀).length ≤ 6*(j:ℝ)+1 := by exact_mod_cast hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) he)
  unfold p₀ at b₁ ⊢
  rw [Links.join,trek_end,Links.along,Links.along,mul_one] at b₁
  exact b₁

#print axioms Next.across

end Tent

end YMCS.Level.PureGuard
