import CellProbabilities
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


/-- A single lower coupling for all defect thresholds, elementary
faces, integration depths, and all three upper periods. -/
def FaceEstimate (l : ℕ+) (ht : 0 < τ) (k : ℤ) (m : ℕ) (α A : ℝ) :=
  ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ∀ p : 0 ≤ B,
    ∀ n : ℕ, ∀ M : Shape, Tall m M →
    let X := canonical l ht k n M B p
    X.good ∧ X.positive ∧ ∀ (e : Site M × Axis) (s : ℝ), 0 ≤ s →
      probability X.e e s ≤ exp A * B^11 * exp (-(α*s*B)) ∧
      probability X.p e s ≤ exp A * B^11 * exp (-(α*s*B))

/-- Pure exponential tail at a prescribed positive Wilson defect.
The threshold coupling is allowed to depend on that defect. -/
def FixedDefect (l : ℕ+) (ht : 0 < τ) (k : ℤ) (m : ℕ) (α s : ℝ) :=
  ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ∀ p : 0 ≤ B,
    ∀ n : ℕ, ∀ M : Shape, Tall m M →
    let X := canonical l ht k n M B p
    ∀ e : Site M × Axis,
      probability X.e e s ≤ exp (-(α*s/2*B)) ∧ probability X.p e s ≤ exp (-(α*s/2*B))

theorem FaceEstimate.fixed {ht : 0 < τ} {α : ℝ}
    (h : FaceEstimate l ht k m α A) (w : 0 < α) (q : 0 < s) :
    FixedDefect l ht k m α s := by
  obtain ⟨B₀,b,v⟩ := h
  obtain ⟨B₁,x⟩ := eventually_atTop.1
    (log_threshold A (show 0 < α*s/2 by positivity))
  refine ⟨max B₀ B₁,b.trans (le_max_left _ _),?_⟩
  intro B i p n M t
  obtain ⟨y,z⟩ := max_le_iff.mp i
  have g := b.trans y
  have u : exp A * B^11 * exp (-(α*s*B)) ≤ exp (-(α*s/2*B)) := by
    rw [← factor_price (zero_lt_one.trans_le g),exp_le_exp]
    linarith only [log_nonneg g,x _ z]
  intro X e
  have a := (v B y p n M t).2.2 e s q.le
  exact ⟨a.1.trans u,a.2.trans u⟩

end
end YMCS.Torus.Vacuum.Forest
