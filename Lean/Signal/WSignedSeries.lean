import WSignedCross
/-! The continuous part of each mixed kernel is the uniform sum of its fixed physical Fourier components. -/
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

theorem series_uniform (q : ℕ) (σ : Date) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ S : Finset Index in atTop, ∀ y : Area,
      dist (∑ m ∈ S, conj (wave m y) * mixed R p q ((σ.val+τ.val)/2) m)
        (smoothPart A B f H Z p q σ τ y) < ε := by
  let x := retained A B H Z q σ
  have u : 0 < ‖x‖+1 := by positivity
  have h := Metric.tendsto_nhds.mp (synthesis A B f H Z p τ) _ (div_pos e u)
  filter_upwards [h] with S d
  intro y
  simp only [← cross A B f H Z p τ q σ,← inner_sum,← map_sum,smoothPart]
  rw [dist_eq_norm,← inner_sub_right,← map_sub]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  rw [LinearIsometryEquiv.norm_map]
  rw [dist_eq_norm,lt_div_iff₀ u] at d
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _)) d

theorem series (q : ℕ) (σ : Date) (y : Area) :
    HasSum (fun m => conj (wave m y) * mixed R p q ((σ.val+τ.val)/2) m)
      (smoothPart A B f H Z p q σ τ y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  exact (series_uniform A B f H Z p τ q σ e).mono fun _ h => h y

#print axioms series_uniform
#print axioms series
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
