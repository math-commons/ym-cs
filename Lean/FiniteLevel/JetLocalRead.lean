import JetLocalSplit
/-!
# Uniform errors of the two symmetric measurements

Half the difference recovers grade one to cubic accuracy. Half the
sum recovers grade two to quartic accuracy, even when the grade and
the polynomial degree differ.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

variable [LinearOrder ι] {S : Finset ι} (h : pulse S X)
    (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P)
include h hv row

theorem isolate :
    ‖(bulk V P v X - bulk V P v (-X))/2 - low V P v X 1‖ ≤ remainder P S 3 ∧
    ‖(bulk V P v X + bulk V P v (-X))/2 - low V P v X 2‖ ≤ remainder P S 4 := by
  have hn := pulse.neg X h
  have a := expand V P v X h hv row
  have b := expand V P v (-X) hn hv row
  simp only [reflect] at b
  have c (d : ℕ) := (absolute V P v X h hv row d).2
  have e (d : ℕ) := (absolute V P v (-X) hn hv row d).2
  constructor
  · have g := step V P v X h hv row 3
    have t := step V P v (-X) hn hv row 3
    rw [reflect] at t
    norm_num at g t b
    have u : (bulk V P v X - bulk V P v (-X))/2 - low V P v X 1 =
        (rest V P v X 3 - rest V P v (-X) 3)/2 := by
      rw [a,b,sub_eq_iff_eq_add.mp g,sub_eq_iff_eq_add.mp t]
      ring
    rw [u,norm_div,Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((norm_sub_le _ _).trans ((add_le_add (c 3) (e 3)).trans_eq (by ring)))
  have u : (bulk V P v X + bulk V P v (-X))/2 - low V P v X 2 =
      (rest V P v X 4 + rest V P v (-X) 4)/2 := by
    rw [a,b]
    ring
  rw [u,norm_div,Complex.norm_ofNat]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((norm_add_le _ _).trans ((add_le_add (c 4) (e 4)).trans_eq (by ring)))

#print axioms isolate
end YMCS.Curvature.Jet.Sparse
end
