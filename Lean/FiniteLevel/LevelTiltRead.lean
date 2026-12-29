import LevelTiltData
/-!
# Exact identification of both fiber masses with the physical retained law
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
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}

theorem TiltData.Disk.same_out (d₀ : f.Disk W I s t price) :
    (f.fiber W I s t).D =ᵐ[(prior M).restrict (Noise.region M s)] outgoing W t I := by
  filter_upwards [ae_restrict_mem (borel M s)] with V hV
  simp only [Contour.Fiber.D,TiltData.fiber,if_pos hV]
  exact (d₀.liftPhase V hV).value

theorem TiltData.Disk.values (d₀ : f.Disk W I s t price) (ht : 0 ≤ t) :
    (capLaw s (I.out W.cut ht)).mass = (f.fiber W I s t).signed ∧
    admitted W s t I = (f.fiber W I s t).positive := by
  rw [signed_cap, positive_cap W s ht]
  exact ⟨integral_congr_ae d₀.same_out.symm,integral_congr_ae (f.same_in W I s t).symm⟩

theorem TiltData.Disk.mass_bounds (d₀ : f.Disk W I s t price) (ht : 0 ≤ t)
    (e : f.Moment W I s t) :
    let b := f.fiber W I s t
    Integrable b.W b.μ ∧ Integrable b.D b.μ ∧
    Integrable (fun V => b.D V * exp (b.A V)) b.μ ∧
    (∫ V, b.D V * exp (b.A V) ∂b.μ) ≤ exp b.V * b.signed := by
  have i₀ : Integrable (incoming W t I) (prior M) :=
    W.cut.int_apply ht I.ia.norm
  have i₁ : Integrable (outgoing W t I) (prior M) := (W.cut.int_apply ht I.ia).norm
  let b := f.fiber W I s t
  have u : (fun V => b.D V * exp (b.A V)) =ᵐ[(prior M).restrict (Noise.region M s)]
      (fun V => outgoing W t I V * exp (f.A V)) := by
    filter_upwards [ae_restrict_mem (borel M s),d₀.same_out] with V hV gV
    change (f.fiber W I s t).D V * exp (b.A V) = _
    rw [gV]
    simp only [b,TiltData.fiber,if_pos hV]
  exact ⟨i₀.restrict.congr (f.same_in W I s t).symm,i₁.restrict.congr d₀.same_out.symm,
    e.1.congr u.symm,(integral_congr_ae u).trans_le (e.2.trans_eq
      (congrArg (exp f.V * ·) (integral_congr_ae d₀.same_out.symm)))⟩

#print axioms TiltData.Disk.values
#print axioms TiltData.Disk.mass_bounds

end YMCS.Level.PureGuard
