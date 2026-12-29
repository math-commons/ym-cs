import LoopTimeChargeBare
/-!
# All other windings on the same row are allowed, including repetitions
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

def row (w : List (Base N)) (g : Line N) := (w.map fun y => bare y g).prod

lemma row_pos (w : List (Base N)) : PositiveType (row w) := by
  induction w with
  | nil => exact PositiveType.one
  | cons y w ih => exact (bare_pos y).mul ih

lemma row_bound (w : List (Base N)) (g : Line N) : ‖row w g‖ ≤ 1 := by
  induction w with
  | nil => simp [row]
  | cons y w ih =>
    change ‖bare y g * row w g‖ ≤ _
    rw [norm_mul]
    exact mul_le_one₀ (bare_bound _ _) (norm_nonneg _) ih

lemma row_eq (w : List (Base N)) {g h : Line N} (a : ∀ y ∈ w, bare y g = bare y h) :
    row w g = row w h := congrArg List.prod (List.map_congr_left a)

def rowTest (x : Base N) (w : List (Base N)) (m : ℕ)
    (a : x ∉ w) (b : ∀ y ∈ w, y.2 = x.2) : Probe x m where
  fn g := entry x g ^ m * row w g
  type := ((entry_pos x).pow m).mul (row_pos w)
  bound g := by
    rw [norm_mul,norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (entry_bound x g)) (norm_nonneg _)
      (row_bound _ _)
  depends g h u := by
    have r : row w g = row w h := row_eq w fun y hy => by rw [bare,bare,u _ (b _ hy)]
    rw [entry,entry,u _ rfl,r]
  pinning l t g := by
    have r : row w (pin x t^l*g) = row w g := by
      apply row_eq
      intro y hy
      have d : y ≠ x := fun z => a (z ▸ hy)
      simp [bare,pin,d]
    rw [r,pin_power,mul_pow,← Complex.exp_nat_mul,mul_assoc]
    ring

end Charge

#print axioms Charge.row_pos
#print axioms Charge.row_bound
#print axioms Charge.row_eq

end YMCS.Torus.WilsonLoop.Time
