import LoopTimeChargeCharacterPositive
/-!
# A whole spectator row of mutually coincident spin characters
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}


abbrev SpinRow (N : Shape) := List (Base N × ℕ)
def characterRow (w : SpinRow N) (g : Line N) :=
  (w.map fun z => character z.2 (g z.1)).prod

lemma character_at (x : Base N) (m : ℕ) :
    PositiveType (fun g : Line N => character m (g x)) := by
  let u : Line N →* SU := ⟨⟨fun g => g x,rfl⟩,fun _ _ => rfl⟩
  exact (character_positive m).pull u (continuous_apply _)

lemma characterRow_positive (w : SpinRow N) : PositiveType (characterRow w) := by
  induction w with
  | nil => exact PositiveType.one
  | cons z w ih => exact (character_at z.1 z.2).mul ih

lemma characterRow_bound (w : SpinRow N) (g : Line N) : ‖characterRow w g‖ ≤ 1 := by
  induction w with
  | nil => simp [characterRow]
  | cons z w ih =>
    change ‖character _ _ * characterRow w g‖ ≤ _
    rw [norm_mul]
    exact mul_le_one₀ (char_bound _ _) (norm_nonneg _) ih

lemma characterRow_eq (w : SpinRow N) {g h : Line N} (a : ∀ z ∈ w, g z.1 = h z.1) :
    characterRow w g = characterRow w h :=
  congrArg List.prod (List.map_congr_left fun z hz => congrArg (character z.2) (a z hz))

end Charge

#print axioms Charge.character_at
#print axioms Charge.characterRow_positive
#print axioms Charge.characterRow_bound
#print axioms Charge.characterRow_eq

end YMCS.Torus.WilsonLoop.Time
