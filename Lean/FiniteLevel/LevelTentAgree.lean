import LevelTentSpin
/-!
# An additive real overlap error is sufficient at each anchor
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
def Agrees (T : OutputSeries M) (ρ b : ℝ) :=
  ∀ {v u : Space M} {g : Frames M}, ‖v‖ ≤ ρ → ‖u‖ ≤ ρ → lift v = rotate g (lift u) →
    sample T ρ u ≤ sample T ρ v + b

lemma Invariant.agrees {T : OutputSeries M} (f : Invariant T ρ) (hb : 0 ≤ b) :
    Agrees T ρ b := fun hv hu e =>
  (f hv hu e).symm.trans_le (le_add_of_nonneg_right hb)

theorem Agrees.estimate {T : OutputSeries M} {v : Space M} (f : Agrees T ρ J)
    (radius : Radius ρ h r) (hy : 0 < ρ) (hv : ‖v‖ ≤ ρ) (eq : V = rotate g (lift v))
    (small : Small (3*r) V) (hb : 0 ≤ b)
    (hT : cost (w (fineMark M) ht.le {locate x}) T ≤ K)
    (field : ∀ e : Site M × Axis, (op.d (V e) 1)^2 ≤
      exp (t * dist (locate x) (locate e.1)) * b) :
    sample T ρ v - sample T ρ 0 ≤ (2/ρ)^2*b*K + J := by
  let Z : Fin 4 → Config M := fun p i => divide ρ (turnPoint V p) i
  have unit (p : Fin 4) (i) : ‖Z p i‖ ≤ 1 := by
    simpa [Z] using scaled_bound (δ:=1) hy
      (by simpa using (radius.spin small p).1 : ‖turnPoint V p‖ ≤ 1*ρ) i
  have zero (i) : ∑ p, Z p i = 0 := by simp [Z,← Complex.ofReal_sum,turnPoint_zero]
  have u := spatial_series ht T x (b:=(2/ρ)^2*b) (by positivity) unit zero
    (fun p i => by simpa [Z] using radius.weight small hy field p i)
  have a₁ := ((Complex.re_le_norm _).trans u).trans
    (mul_le_mul_of_nonneg_left hT (by positivity))
  rw [Complex.re_sum] at a₁
  have a₂ : ∑ _p : Fin 4, (sample T ρ v - sample T ρ 0 - J) ≤
      4*((2/ρ)^2*b)*K := by
    refine le_trans (sum_le_sum ?_) a₁
    intro p _
    have e₀ : lift (turnPoint V p) = rotate (halfSpin p * g) (lift v) := by
      rw [(radius.spin small p).2,eq,rotate_both]
    have a₃ := f (radius.spin small p).1 hv e₀
    rw [Complex.sub_re]
    have e₁ : sample T ρ 0 = (Hol.eval T 0).re := by
      simp [sample,divide,show unpack (0:Space M) = 0 from rfl]
      rfl
    rw [e₁]
    change _ ≤ sample T ρ (turnPoint V p) - _
    linarith only [a₃]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at a₂
  linarith only [a₂]

#print axioms Invariant.agrees
#print axioms Agrees.estimate

end Tent

end YMCS.Level.PureGuard
