import LoopTimeChargeCharacterRow
/-!
# A charged probe with arbitrary normalized higher-spin spectators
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


def spinTestRow (x : Base N) (w : SpinRow N) (m : ℕ)
    (a : ∀ z ∈ w, z.1 ≠ x) (b : ∀ z ∈ w, z.1.2 = x.2) : Probe x m where
  fn g := entry x g ^ m * characterRow w g
  type := ((entry_pos x).pow m).mul (characterRow_positive w)
  bound g := by
    rw [norm_mul,norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (entry_bound x g)) (norm_nonneg _)
      (characterRow_bound _ _)
  depends g h u := by
    have r : characterRow w g = characterRow w h := characterRow_eq w fun z hz => u _ (b _ hz)
    rw [entry,entry,u _ rfl,r]
  pinning l t g := by
    have r : characterRow w (pin x t^l*g) = characterRow w g := by
      apply characterRow_eq
      intro y hy
      simp [pin,a y hy]
    rw [r,pin_power,mul_pow,← Complex.exp_nat_mul,mul_assoc]
    ring

variable (e : (N 2).val = n+1)

def spinValue (w : SpinRow N) (U : Field N) :=
  (w.map fun z => observable e z.1 z.2 U).prod

lemma spinValue_cont (w : SpinRow N) : Continuous (spinValue e w) := by
  induction w with
  | nil => exact continuous_const
  | cons z w ih => exact (obs_cont _ _ _).mul ih

lemma spinValue_loop (w : SpinRow N) (U : Field N) (a : Line N) :
    characterRow w (loop e (U,a)) = spinValue e w U := by
  unfold characterRow spinValue
  apply congrArg List.prod
  apply List.map_congr_left
  intro y _
  rw [loop_conjugated,char_invariant,observable]

end Charge

#print axioms Charge.spinValue_cont
#print axioms Charge.spinValue_loop

end YMCS.Torus.WilsonLoop.Time
