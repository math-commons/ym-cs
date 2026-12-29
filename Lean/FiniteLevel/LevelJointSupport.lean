import LevelJointTree
/-!
# Exact outer collar for a coupled pair on the retained cut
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

namespace Joint
open Metric ZeroFree
variable {R B v θ price : ℝ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g m b₀ : X → ℝ}
variable {m₀ : Field M → ℝ} {φ : Field M → Field (fine l M) → ℝ}
variable {δ p w r₀ ρ₁ : ℝ} {d : ℕ} {U₁ : Field (fine l M)}
variable {I₁ : Laws (fine l M)} {ψ : Field (fine l M) → ℝ} {a₀ b₁ : ℝ}
variable {κ C₁ D₁ S : ℝ}
def outer (a : ℝ) := (4*a)^2/2

theorem support (guards : Guards W₀ a s r) (hV : V ∈ Noise.region M s)
    (active : W₀.cut.K t U₁ V ≠ 0) : U₁ ∈ Noise.region (fine l M) (outer a) := by
  have p : W₀.cut.accept U₁ V = 1 := by
    have z : W₀.cut.accept U₁ V ≠ 0 := fun e => active (by rw [Cut.K,e,mul_zero])
    simp only [Comparison.Window.cut,Set.indicator] at z ⊢
    split
    · rfl
    · rename_i n₀
      rw [if_neg n₀] at z
      exact False.elim (z rfl)
  obtain ⟨g,_,_,_,b,c₀⟩ := guards
  rw [← show g.beyond = Noise.region (fine l M) (outer a) from b]
  apply g.out U₁ (V * (Vacuum.predict l M U₁)⁻¹)
  rw [c₀]
  simp only [Noise.event,Set.mem_setOf_eq,Noise.emit,inv_mul_cancel_right]
  exact ⟨p,hV⟩

def raiseBy (I : Laws M) (S κ β : ℝ)
    (i : Integrable (Forest.tilted (cappedWeight S I) κ β) (prior M)) : Laws M :=
  {I with a := fun U => ↑(Forest.tilted (cappedWeight S I) κ β U), ia := i.ofReal}

lemma raised (i : Integrable (Forest.tilted (cappedWeight S I) κ β) (prior M)) (U : Field M) :
    ‖(raiseBy I S κ β i).a U‖ = Forest.tilted (cappedWeight S I) κ β U := by
  simp only [raiseBy,Complex.norm_real,Forest.tilted]
  exact Real.norm_of_nonneg (mul_nonneg (cap_nn _ _ _) (exp_pos _).le)

#print axioms support
#print axioms raised

end Joint

end YMCS.Level.PureGuard
