import WSignedParseval
/-! Fourier coefficients of mixed pairs with different times and sides. -/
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

def mixed (R : Responses) (p q : ℕ) (t : ℝ) (m : Index) :=
  R p q (window m) (window m) t - 1

theorem cross (q : ℕ) (σ : Date) (m : Index) (y : Area) :
    ⟪retained A B H Z q σ,translation A B f (-y) (probes A B (p,window m,τ))⟫_ℂ =
      conj (wave m y) * mixed R p q ((σ.val+τ.val)/2) m := by
  have e : wave m (-y) = conj (wave m y) := by
    rw [← Complex.inv_eq_conj (wave_norm _ _)]
    apply eq_inv_of_mul_eq_one_left
    rw [← wave_add,neg_add_cancel]
    simp [wave]
  rw [eigen A B f H Z,inner_smul_right,e,← inner_conj_symm,
    cross_projection A B f H Z,inner_conj_symm,probe_inner]
  rfl

#print axioms cross
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
