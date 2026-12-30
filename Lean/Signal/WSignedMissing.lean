import WSignedParseval
/-! The unresolved thermal law measures precisely the escaped spatial power. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace SpectralOrder
variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {W : ℕ → ℕ → ℝ → ℂ} (A : TorusLimit M b k L θ R)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Reconstruction.Point → E} (B : Reconstruction.Represents (shelf R) A.positive A.time φ)
    [CompleteSpace E] (f : RefinesSpace M)
    (H : Records M b k (sidesWithPoint L) (weightsWithPoint M) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Reconstruction.Point → D} {g : JointPositive W}
    {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (Z : Reconstruction.Represents W g c ψ) (p : ℕ) (τ : Date)

include B f H Z

theorem loss :
    deficit (sharp W p) R p (τ.val-1/2) = ‖residual A B H Z p τ‖^2 := by
  rw [deficit,axis,add_sub_cancel,resolved,(parseval A B f H Z p τ).tsum_eq,sharp,
    ← budget_split A B H Z p τ,add_sub_cancel_left]

theorem equality_iff (lt : θ < 1) :
    sharp W p τ.val - 1 = ∑' m, (curve R p m τ.val).re ↔
      Reconstruction.regular M b k (fun i => L i p) θ := by
  have e := loss A B f H Z p τ
  rw [deficit,axis,add_sub_cancel,resolved] at e
  rw [← sub_eq_zero,e,sharp_retention A B f H Z lt p τ]
  simp

theorem energy_loss :
    ∃! ρ : FiniteMeasure ℝ, Laplace ρ (deficit (sharp W p) R p) ∧
      ∀ τ : Date, (∫ E, Real.exp ((τ.val-1/2)*E) ∂(ρ:Measure ℝ)) = ‖residual A B H Z p τ‖^2 := by
  obtain ⟨ρ,d,e⟩ := spectral_deficit A (sharp_rep A H p) f
  refine ⟨ρ,⟨d,?_⟩,fun _ v => e _ v.1⟩
  intro τ
  rw [← loss A B f H Z]
  exact d.represents _ ⟨by linarith [τ.2.1],by linarith [τ.2.2]⟩

#print axioms loss
#print axioms equality_iff
#print axioms energy_loss
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
