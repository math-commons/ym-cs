import WSignedPhysical
/-! Uncut sharp and fixed-character Wilson correlations for every integer determinant power. -/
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

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

theorem wilson_pairs :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val → ∀ j : ℤ,
      ∃ H : ℕ, ∀ h : ℕ+, H ≤ h.val → ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α ∧
      ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (G D : ℝ → ℝ) (m : Index),
        StrictMono ψ ∧ PairLimit (Mesh l h ∘ (φ ∘ ψ)) (ScaleAt l h z ∘ (φ ∘ ψ)) j
          (side l h.val (10*α) ∘ (φ ∘ ψ)) G D m := by
  obtain ⟨L,y⟩ := regimes
  refine ⟨L,?_⟩
  intro l o g b j
  obtain ⟨_,_,_,H,r⟩ := y l o g b j.natAbs
  refine ⟨H,?_⟩
  intro h c
  filter_upwards [r h c (1/2) (by norm_num) (by norm_num),self_mem_nhdsWithin] with α a v
  refine ⟨v,?_⟩
  filter_upwards [a.2] with z e
  refine ⟨e.1,?_⟩
  intro φ i
  obtain ⟨ψ,w,f⟩ := e.2.extract a.1 i
  obtain ⟨G,D,m,A⟩ := physical f
  exact ⟨ψ,G,D,m,w,A⟩

#print axioms wilson_pairs

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
