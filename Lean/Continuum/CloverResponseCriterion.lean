import CloverResponseEliminate
/-! The new exact exterior criterion in the pure model and an all-level identity retaining the charges. -/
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

def Exterior (k : ℤ) (ρ : ℝ) :=
  ∀ L ∈ sizes, ∃ z, Tendsto (gap ρ k (@exteriorMean)) (approach thermalNode L) (𝓝 z)

def Boxes (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    ∃ δ : ℝ, 0 < δ ∧ Spacing X δ ∧
      ∃ z, Tendsto (coarse δ k p) (approach fieldNode X) (𝓝 z)

theorem pure_gap (ρ : ℝ) : firstReal 0 = gap ρ 0 (@exteriorMean) := by
  funext r
  rw [gap_identity ρ]
  simp only [gap,shiftCost,price_zero,Complex.zero_re,sub_zero,zero_div,add_zero]

theorem boxes_iff : SeparatedProducts 0 ↔ Boxes 0 := by
  constructor
  · intro e n h p X b
    obtain ⟨δ,d,v⟩ := positive_spacing b
    obtain ⟨z,g⟩ := e n h p X b
    exact ⟨δ,d,v,z,g.congr' (pure_coarse b d v p)⟩
  intro e n h p X b
  obtain ⟨_,d,v,z,g⟩ := e n h p X b
  exact ⟨z,g.congr' (pure_coarse b d v p).symm⟩

theorem pure_criterion (ρ : ℝ) (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g 0 R ↔ Exterior 0 ρ ∧ Boxes 0 := by
  rw [clover_criterion 0 a b,boxes_iff,FirstEstimate,pure_gap ρ]
  rfl

end YMCS.Marked.Replicas
end
