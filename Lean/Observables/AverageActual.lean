import AverageScaled

/-!
# Single-matrix tests on the common calibrated refinement sequence
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Average
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}


open Matrix
open scoped ComplexOrder MatrixOrder
variable {P₀ Q₁ W₁ : Matrix H.J H.J ℂ}
  {τ : ℕ → ℝ}

open scoped Matrix.Norms.Frobenius
variable {I : Type} [Fintype I] {Y Z U₀ V₁ : Matrix I I ℂ}
  {κ : Type} [Fintype κ] {η γ : ℝ}

theorem physical (l : ℕ) :
    ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R x y, Nonempty (Tower α (truePrice α 1 l) 1 l R x y)) ∧
      ∀ (r : ℕ) (A D : ℝ), 0 < r → 1 < A → A ≤ D →
      ((∀ B ≥ 0, Witness α (truePrice α 1 l) 1 l r A D B) ↔ ThermalBound.Scalar l r) ∧
      ((∀ B ≥ 0, Witness α (truePrice α 1 l) 1 l r A D B) →
        InfiniteBox.Constructed l ∧ Padding.Spectral l) := by
  obtain ⟨P,α,a,_,i,v,f,y,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨α,i,v,y,?_⟩
  intro r A D j o u
  have e := (scaled f i v a one_pos o u j).trans (AlongTime.Window.standard_iff a)
  exact ⟨e,fun h => ⟨InfiniteBox.construct (e.mp h),Padding.spectral (e.mp h)⟩⟩

#print axioms physical

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
