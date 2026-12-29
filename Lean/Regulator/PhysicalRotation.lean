import VaryingWeight
import ExactTower
import RotateMasks

open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice
open Prediction Cells Schur.Estimate LatticePaths
open scoped Classical
noncomputable section
variable (l : ℕ+) (M : Shape)

variable {l M}
open Vertices OutputRow PatchLaw

variable {α : Type} [LinearOrder (Free l M)] (V₀ : Input (Free l M) α Colour.Triple ℂ)
    (P : Parameters)

def Reads {F : Field (fine l M) → ℝ} {τ : ℝ} {V : Field M} {U : Field (fine l M)}
    (W : Form (bare l M τ F V U)) (D : Field (fine l M) → ℂ) (v : α → ℂ) :=
  D U ≠ 0 ∧ ∀ X : Modes l M, (∀ i, ‖X i‖ ≤ P.δ/P.t) →
    Complex.exp (exponent V₀ P univ v X) = varying W D P.t X

variable {τ : ℝ} {F : Field (fine l M) → ℝ} {V : Field M}
    {U : Field (fine l M)} {g : Frames M}
    (W : Form (bare l M τ F V U))
    (W' : Form (bare l M τ F (rotate g V) (rotate (expand l M g) U)))
    (h : Previous F U g)

variable {D : Field (fine l M) → ℂ} {u v : α → ℂ}

include h in
theorem physical_rotation (a : Reads V₀ P W D u) (b : Reads V₀ P W' D v)
    (start : agrees D g U)
    (last : ∀ X : Modes l M, (∀ i, ‖X i‖ ≤ P.δ/P.t) →
      agrees D g (displace l M U (offset W P.t X).ofLp)) :
    Rotated V₀ P v u := by
  refine ⟨fun i => (high l M g i).symm,?_⟩
  intro X hX
  let Y : Modes l M := fun i => (high l M g i).symm (X i)
  have inside (i) : ‖Y i‖ ≤ P.δ/P.t := by simpa [Y] using hX i
  have e := varying_pair W W' h D P.t Y start (last _ inside)
  have c : (fun i => high l M g i (Y i)) = X := by ext i; simp [Y]
  rw [c] at e
  exact (b.2 X hX).trans (e.trans (a.2 Y inside).symm)

variable (W₀ : Form (bare l M τ energy V U))
    (W₁ : Form (bare l M τ energy (rotate g V) (rotate (expand l M g) U)))

/-- At the Wilson input the two invariances follow from the original
density and plaquette laws. Reads is the remaining real chart test. -/
theorem first (a : Reads V₀ P W₀ D u) (b : Reads V₀ P W₁ D v)
    (adm : Admitted D) : Rotated V₀ P v u := by
  have prior : Previous energy U g :=
    Eventually.of_forall fun _ => energy_rotated _ _
  exact physical_rotation V₀ P W₀ W₁ prior a b (adm.inv _ _) (fun _ _ => adm.inv _ _)

end
end YMCS.Torus.Vacuum.Slice
