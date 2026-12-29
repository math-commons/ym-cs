import PhysicalRotation
import ReadAllocation

open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice
open Prediction Cells Schur.Estimate LatticePaths
open scoped Classical
noncomputable section
variable (l : ℕ+) (M : Shape)

variable {l M}
open Vertices OutputRow PatchLaw CountableRows Occurrence
open AbsoluteComposition MeasureTheory Ward

variable {α J X : Type} [LinearOrder (Free l M)] [Countable α]
    (V₀ : Input (Free l M) α Colour.Triple ℂ) (P : Parameters)
    (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure]
    (row : Row V₀ P) (slack : P.t < P.u) (ph : Physical V₀)
    (γ : α → J →₀ ℕ) {v : α → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1)
    (T : J → Series X) (ht : ∀ j, ‖T j‖ ≤ 1)
    {a b : X → ℝ} (ha : Scalar.fitsUnit a) (hb : Scalar.fitsUnit b)

variable {τ : ℝ} {F : Field (fine l M) → ℝ} {V : Field M}
    {U : Field (fine l M)} {g : Frames M}
    (W : Form (bare l M τ F V U))
    (W' : Form (bare l M τ F (rotate g V) (rotate (expand l M g) U)))
    (h : Previous F U g)

variable {D : Field (fine l M) → ℂ}

include row slack ph hv ht ha hb

include h in
/-- A pair of real stationary centers related by the lifted corner
frames. Equality is deduced for every allocated high log, including
its full evaluation after background substitution. -/
theorem allocation (p : Reads V₀ P W D (decorated γ T v a))
    (q : Reads V₀ P W' D (decorated γ T v b))
    (start : agrees D g U)
    (last : ∀ X : Modes l M, (∀ i, ‖X i‖ ≤ P.δ/P.t) →
      agrees D g (displace l M U (offset W P.t X).ofLp)) (i : Free l M) :
    Scalar.value (subst (output V₀ P μ γ v i) T) b =
    Scalar.value (subst (output V₀ P μ γ v i) T) a := by
  have dim : Module.finrank ℝ Colour.Triple = 3 := by simp [Colour.Triple,Axis]
  exact OutputRow.equal V₀ P μ dim row slack γ hv T ht ph hb ha
    (physical_rotation V₀ P W W' h p q start last) i

variable (W₀ : Form (bare l M τ energy V U))
    (W₁ : Form (bare l M τ energy (rotate g V) (rotate (expand l M g) U)))

theorem first_allocation (p : Reads V₀ P W₀ D (decorated γ T v a))
    (q : Reads V₀ P W₁ D (decorated γ T v b)) (adm : Admitted D) (i : Free l M) :
    Scalar.value (subst (output V₀ P μ γ v i) T) b =
    Scalar.value (subst (output V₀ P μ γ v i) T) a := by
  have dim : Module.finrank ℝ Colour.Triple = 3 := by simp [Colour.Triple,Axis]
  exact OutputRow.equal V₀ P μ dim row slack γ hv T ht ph hb ha
    (first V₀ P W₀ W₁ p q adm) i

end
end YMCS.Torus.Vacuum.Slice
