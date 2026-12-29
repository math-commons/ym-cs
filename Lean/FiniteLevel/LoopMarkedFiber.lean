import LoopMarkedRestore

/-!
# Equality in the absolute tag algebra for the signed conditional measure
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

include T₁ h hv r a₀

lemma packed_integrable :
    Integrable (fun X => weigh (chartLaw v T₁ G ε δ X) (seriesAt R₁ (angleAt L v s ε X)))
      (cubeLaw l M ε δ) := by
  have j := (density_integrable L R₁ Z v T₁ r hv h).div_const
    (partition (δ/ε) (signedPacket T₁ G ε (δ/ε)))
  exact weigh_integrable R₁ j (angular_meas L R₁ v T₁ r hv a₀)
    ((Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple) a₀).full.mono
      (angular_unit L v T₁ r hv))

theorem packed_eq [Fintype U] :
    packed L R₁ Z v s ε =
      ∫ X, weigh (chartLaw v T₁ G ε δ X) (seriesAt R₁ (angleAt L v s ε X)) ∂cubeLaw l M ε δ :=
  average_eq R₁ (packed_integrable L R₁ Z v T₁ r hv h a₀)
    ((Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple) a₀).full.mono
      (angular_unit L v T₁ r hv)) (packed_ev L R₁ Z v T₁ r hv h a₀)

theorem packed_entry [Fintype U] (m : U →₀ ℕ) :
    entry m (packed L R₁ Z v s ε) =
      ∫ X, chartLaw v T₁ G ε δ X * entry m (seriesAt R₁ (angleAt L v s ε X))
        ∂cubeLaw l M ε δ := by
  rw [packed_eq L R₁ Z v T₁ r hv h a₀]
  exact average_entry m (packed_integrable L R₁ Z v T₁ r hv h a₀)

#print axioms packed_integrable
#print axioms packed_eq
#print axioms packed_entry
end YMCS.Torus.WilsonLoop.Marked
