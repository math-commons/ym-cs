import WSignedMissing
import WilsonSpaceCompactAttain
/-! Saturation at one time is equivalent to spectral resolution and stability under all small spatial shifts. -/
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

open BandSignal
variable {μ : FiniteMeasure ℝ} {ν : Index → FiniteMeasure ℝ}

theorem full_resolution (lt : θ < 1)
    (d : Laplace μ (axis (sharp W p))) (v : ∀ m, Laplace (ν m) (transform R p m)) :
    (μ : Measure ℝ) = Measure.sum (fun m => (ν m : Measure ℝ)) ↔
      Reconstruction.regular M b k (fun i => L i p) θ := by
  obtain ⟨σ,e,_,y,_⟩ := sum_law A (sharp_rep A H p) f d v
  rw [← e]
  constructor
  · intro q
    have w := d.represents 0 (by norm_num [interval])
    rw [q,y.represents 0 (by norm_num [interval]),axis,add_zero] at w
    exact (equality_iff A B f H Z p ⟨1/2,by norm_num⟩ lt).mp w.symm
  intro reg
  apply congrArg FiniteMeasure.toMeasure
  refine d.unique (y.congr ?_)
  intro s q
  exact ((equality_iff A B f H Z p ⟨1/2+s,⟨by linarith [q.1],by linarith [q.2]⟩⟩ lt).mpr reg).symm

theorem one_date (lt : θ < 1) (q : ℕ)
    (e : sharp W p τ.val - 1 = ∑' m, (curve R p m τ.val).re)
    {I : Set Date} (h : IsCompact I) {ε : ℝ} (y : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s ∈ I, ∀ t ∈ I, ∀ v x : Plane.Base (M i),
      dist (plate M b k L p q i (slotAt (span M) ((s.val+t.val)/2) i) v x)
        (smoothPart A B f H Z p q s t (chart _ (v-x))) ≤ ε :=
  uniform_if_regular A B f H Z lt p q (Or.inl ((equality_iff A B f H Z p τ lt).mp e)) h y

#print axioms full_resolution
#print axioms one_date
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
