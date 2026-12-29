import CellConditional
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {k : ℤ} {m : ℕ} {τ α A D : ℝ} {ht : 0 < τ}

/-- Uniform over tests, hence a bound in total variation. Both
conditional expectations use their own survival probability. -/
def ConditionalControl (l : ℕ+) (ht : 0 < τ) (k : ℤ) (m : ℕ) (α A D : ℝ) :=
  ∃ b : ℝ, 1 ≤ b ∧ ∀ B : ℝ, b ≤ B → ∀ p : 0 ≤ B, ∀ δ : ℝ, 0 ≤ δ →
    ∀ n : ℕ, ∀ M : Shape, Tall m M →
      let ε := 12*count M*exp (-δ)/B^4
      ε < 1 → ∀ f : Test M,
      let x := chancesOf (canonical l ht k n M B p) f
      let y := survivors l ht k A α D δ n M B p f
      let z := survivors l ht k A α D δ n M B p (Test.sure M)
      (0 < z.1 ∧ |y.1/z.1-x.1| ≤ ε) ∧ (0 < z.2 ∧ |y.2/z.2-x.2| ≤ ε)

theorem JointControl.conditional (h : JointControl l ht k m α A D) :
    ConditionalControl l ht k m α A D := by
  obtain ⟨b,h,j⟩ := h
  refine ⟨b,h,?_⟩
  intro B g p δ d n M t ε a f
  have q := (j B g p δ d n M t).2
  have u := q (Test.sure M)
  dsimp only at u
  rw [chances_one (canonical_pair l ht k n M B p).2] at u
  have v := q f
  have z := survivors_nonneg l ht k A α D δ n p f
  have w := survivors_mono l ht k A α D δ n p f (Test.sure M) (f.hi)
  exact ⟨conditional_error a u.1.1 u.2.1 z.1 w.1 v.1.1 v.2.1,
    conditional_error a u.1.2 u.2.2 z.2 w.2 v.1.2 v.2.2⟩
end
end YMCS.Torus.Vacuum.Forest
