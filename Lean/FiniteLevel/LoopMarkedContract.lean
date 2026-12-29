import LoopMarkedFiber

/-!
# Arbitrary finite complex linear combinations of slot coefficients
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

variable (r : ReadsLift s E t b ε δ L) (hv : ‖v‖ ≤ b)
    (h : Whole (includeLow _ _) (tagged L U) R₁ s E t b ε δ G Z)
    (a₀ : 0 < δ/ε)

def collect [Fintype I] (m : I → U →₀ ℕ) (a : I → ℂ) : Series U →L[ℝ] ℂ :=
  ∑ i, a i • projection (m i)

lemma collect_eval [Fintype I] (m : I → U →₀ ℕ) (a : I → ℂ) (F : Series U) :
    collect m a F = ∑ i, a i * entry (m i) F := by
  rw [collect,_root_.sum_apply]
  rfl

def Respects (C : Series U →L[ℝ] ℂ) : Prop := ∀ c F, C (weigh c F) = c * C F

lemma collect_scale [Fintype I] (m : I → U →₀ ℕ) (a : I → ℂ) : Respects (collect m a) := by
  intro c F
  rw [collect_eval,collect_eval,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [entry_weigh,mul_left_comm]

variable [Fintype U] (C : Series U →L[ℝ] ℂ) (c₀ : Respects C)
include T₁ h hv r a₀ c₀
theorem packed_linear :
    C (packed L R₁ Z v s ε) =
      ∫ X, chartLaw v T₁ G ε δ X * C (seriesAt R₁ (angleAt L v s ε X))
        ∂cubeLaw l M ε δ := by
  rw [packed_eq L R₁ Z v T₁ r hv h a₀,← C.integral_comp_comm
    (packed_integrable L R₁ Z v T₁ r hv h a₀)]
  simp_rw [show ∀ c F, C (weigh c F) = c * C F from c₀]

theorem packed_orbit (f : Field (fine l M) → ℂ)
    (inv : ∀ g X, f (rotate g X) = f X)
    (eq : ∀ y : AngleSlot (fine l M) → ℝ, ‖y‖ ≤ b →
      C (seriesAt R₁ (rc y)) = f (expPoint t y)) :
    C (packed L R₁ Z v s ε) =
      ∫ X, chartLaw v T₁ G ε δ X * f (displaced T₁ ε X) ∂cubeLaw l M ε δ := by
  rw [packed_linear L R₁ Z v T₁ r hv h a₀ C c₀]
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple) a₀).full]
    with X hX
  obtain ⟨y,hy,⟨g,j⟩,k⟩ := angular_orbit L v T₁ r hv X hX
  rw [k,eq y hy,j,inv]

#print axioms collect_eval
#print axioms collect_scale
#print axioms packed_linear
#print axioms packed_orbit
end YMCS.Torus.WilsonLoop.Marked
