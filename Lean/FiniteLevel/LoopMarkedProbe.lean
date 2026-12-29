import LoopMarkedContract
import ProbePhysical

/-!
# Physical marked push after contraction to a gauge-invariant observable
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)

open YMCS.MeanSeries
open ScoreRows.Propagation.Assembly.Moving Comparison
open scoped YMCS.AbsoluteSeries
variable {U : Type} (L : JointLift l M)
    (R₁ : Series (AngleSlot (fine l M) ⊕ U)) (Z : Series (AngleSlot M ⊕ U))
    (v : AngleSlot M → ℝ) (T₁ : CoreForm E t v)

open YMCS.Marked.XJ.Match.Compatible
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined
open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open YMCS.MarkedIntegral (Bounded)
open Forest.Repeated Comparison.Window
variable {k : ℤ} {p₀ : Setup l τ k} {γ κ : ℝ}
    {D₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β₀ τ D₀}
    {W₀ : Comparison.Window l M} {J₀ : Laws (fine l M)} {hs : 0 ≤ heat τ ε}
    (test : LayerCut p₀.t p₀.c p₀.b ε p₀.ε (rateOut p₀.s₂) γ κ E₀ E J₀ W₀ hs)
    (he : 0 < ε) (r : ReadsLift p₀.s₂ E p₀.t p₀.c ε p₀.ε L)
    (Y : Field M) (g : Frames M) (rep : Torus.rotate g Y = expPoint p₀.t v)
    (hv : ‖v‖ ≤ p₀.c) (T₂ : CoreForm E p₀.t v)

variable [Fintype U] (C : Series U →L[ℝ] ℂ) (c₀ : Respects C)
    (f : Field (fine l M) → ℂ) (bf : Bounded f) (inv : GaugeFixed f)
    (eq : ∀ y : AngleSlot (fine l M) → ℝ, ‖y‖ ≤ p₀.c →
      C (seriesAt R₁ (rc y)) = f (expPoint p₀.t y))
    (h : Whole (includeLow _ _) (tagged L U) R₁ p₀.s₂ E p₀.t p₀.c ε p₀.ε J₀.a Z)

include test he r rep hv T₂ c₀ bf inv eq h
theorem packed_push :
    markedPush W₀.cut (heat τ ε) J₀ f Y =
      W₀.cut.applyK (heat τ ε) J₀.a Y * C (packed L R₁ Z v p₀.s₂ ε) := by
  rw [chart_probe test he hv g rep T₂ bf inv,
    packed_orbit L R₁ Z v T₂ r hv h (div_pos p₀.room.scale he) C c₀ f inv eq]
  rfl

theorem packed_normalized :
    markedPush W₀.cut (heat τ ε) J₀ f Y / W₀.cut.applyK (heat τ ε) J₀.a Y =
      C (packed L R₁ Z v p₀.s₂ ε) := by
  have z : W₀.cut.applyK (heat τ ε) J₀.a Y ≠ 0 := by
    rw [← (W₀.closed test.read.regular.a hs).inv g Y,rep]
    exact chart_live test hv
  rw [packed_push L R₁ Z v test he r Y g rep hv T₂ C c₀ f bf inv eq h,mul_div_cancel_left₀ _ z]

#print axioms packed_push
#print axioms packed_normalized
end YMCS.Torus.WilsonLoop.Marked
