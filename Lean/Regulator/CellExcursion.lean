import CellScanProof
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

variable {m : ℕ}

variable {α δ : ℝ} {ht : 0 < τ}

/-- The probability of at least one excess across all faces and all
grids is at most six times the terminal count times exp(-δ)/B^4.
The test uses the actual normalized transition at every step. -/
def Excursion (l : ℕ+) (ht : 0 < τ) (k : ℤ) (m : ℕ) (α A : ℝ) :=
  ∃ b : ℝ, 1 ≤ b ∧ ∀ B : ℝ, b ≤ B → ∀ p : 0 ≤ B, ∀ δ : ℝ, 0 ≤ δ →
    ∀ n : ℕ, ∀ M : Shape, Tall m M →
      scan l ht k A α δ n M B p (noneLeft M) ≤
        both (6*count M*exp (-δ)/B^4)

theorem FaceEstimate.excursion (t : FaceEstimate l ht k m α A) (hl : 2 ≤ l.val)
    (u : 0 < α) (w : 0 ≤ A) : Excursion l ht k m α A := by
  obtain ⟨b,h,v⟩ := t.multi hl u w
  refine ⟨b,h,?_⟩
  intro B q p δ d n M a
  have z (X : Laws M) : chancesOf X (noneLeft M) = 0 := by
    simp [chancesOf,Test.pure,Test.doubled,noneLeft]
  have r := v B q p δ d n M a (noneLeft M)
  rwa [z,add_zero,show 2*risk M δ B = 6*count M*exp (-δ)/B^4 by unfold risk; ring] at r
end
end YMCS.Torus.Vacuum.Forest
