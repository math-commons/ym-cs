import WSignedSeries
import WSignedResolution
/-! The common Wilson extraction resolves every sharp diagonal up to one positive missing law. -/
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

structure Decomposition (M : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (θ : ℝ) (R : Responses) (W : ℕ → ℕ → ℝ → ℂ) (C : ℕ → ℕ → Date × Area → ℂ) : Prop where
  fourier : ∀ p q (τ : Date) (ε : ℝ), 0 < ε → ∀ᶠ S : Finset Index in atTop, ∀ y : Area,
    dist (∑ m ∈ S, conj (wave m y) * mixed R p q τ.val m) (C p q (τ,y)) < ε
  split : ∀ p, ∃! ρ : FiniteMeasure ℝ, Laplace ρ (deficit (sharp W p) R p)
  remainder : ∀ p (τ : Date), deficit (sharp W p) R p (τ.val-1/2) =
    sharp W p τ.val - 1 - (C p p (τ,0)).re
  criterion : ∀ p (τ : Date), sharp W p τ.val - 1 = resolved R p τ.val ↔
    Reconstruction.regular M b k (fun i => L i p) θ
  uniform : ∀ p q (τ : Date), sharp W p τ.val - 1 = resolved R p τ.val →
    ∀ I : Set Date, IsCompact I → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ t ∈ I, ∀ v x : Plane.Base (M i),
        dist (plate M b k L p q i (slotAt (span M) t.val i) v x)
          (C p q (t,chart _ (v-x))) ≤ ε

theorem decomposition (lt : θ < 1) :
    Decomposition M b k L θ R W
      (fun p q x => smoothPart A B f H Z p q x.1 x.1 x.2) := by
  refine ⟨?_,fun p => spectral_deficit A (sharp_rep A H p) f,?_,
    fun p τ => equality_iff A B f H Z p τ lt,?_⟩
  · intro p q τ ε e
    simpa only [show (τ.val+τ.val)/2=τ.val by ring] using series_uniform A B f H Z p τ q τ e
  · intro p τ
    rw [deficit,axis,add_sub_cancel,resolved,(parseval A B f H Z p τ).tsum_eq]
    simp only [smoothPart,neg_zero,group_zero,← RCLike.re_to_complex,inner_self_eq_norm_sq]
  intro p q τ j I h ε e
  filter_upwards [one_date A B f H Z p τ lt q j h e] with i d
  intro t u v x
  simpa only [show (t.val+t.val)/2=t.val by ring] using d t u t u v x

#print axioms decomposition
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
