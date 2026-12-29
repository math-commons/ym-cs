import CloverResponseTransfer
import CloverResponseSmear
/-! A sufficient fixed-torus theorem combining the contact-inclusive row test, the clover correction and the separated exterior estimates. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

def ExteriorControl (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    ∃ δ : ℝ, 0 < δ ∧ Spacing X δ ∧
      (∀ i, Tendsto (slotBudget δ k p i) (approach fieldNode X) (𝓝 0)) ∧
        ∃ z, Tendsto (exteriorRead δ k p) (approach fieldNode X) (𝓝 z)

theorem products (c : ExteriorControl k) : SeparatedProducts k := by
  intro n q p X h
  obtain ⟨_,b,v,d,z,w⟩ := c n q p X h
  exact ⟨z,transfer h b v k p d w⟩

theorem combined (a : 0 < g) (b : 0 < R)
    (r : ∀ L ∈ sizes, Integrated k L)
    (j : ∀ L ∈ sizes, ∃ z, Tendsto (remainder k) (approach thermalNode L) (𝓝 z))
    (c : ExteriorControl k) :
    FixedTorusLimit g k R := by
  rw [clover_criterion k a b]
  exact ⟨first_of_window (fun L h => window_of_rows h (r L h)) j,products c⟩

end YMCS.Marked.Replicas
end
