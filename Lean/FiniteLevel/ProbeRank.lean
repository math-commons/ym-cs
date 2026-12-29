import ProbeOpen
/-!
# Soft spatial restrictions suffice for exactly the same thermal rank test
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane CapSignal SiteCut.MomentCap
variable (n m j : ℕ)

variable (l : ℕ) {b : ℝ}

theorem in_neighborhood {s : Set (Links (spatial n m j))} (hs : IsOpen s) {x} (hx : x ∈ s)
    (v : b * CapSignal.part (regularGrid m) l n 1 j * shortWall n m j l x <
      longWall n m j l x) :
    ∃ f : Links (spatial n m j) → ℝ, Continuous f ∧ (∀ y, f y ∈ Set.Icc (0:ℝ) 1) ∧
      f x = 1 ∧ (∀ y, y ∉ s → f y = 0) ∧
      b * CapSignal.part (regularGrid m) l n 1 j *
        (shortProbe n m j l (fun y => (f y : ℂ))).re <
        (longProbe n m j l (fun y => (f y : ℂ))).re := by
  have c : Continuous (shortWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (first_count n m j) l _ _)
  have d : Continuous (longWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (second_count n m j) l _ _)
  haveI : (sides (spatial n m j)).IsHaarMeasure := Measure.pi.isHaarMeasure _
  obtain ⟨f,cf,range,atx,off,h⟩ := local_probe (μ:=sides (spatial n m j)) c d _ hs hx v
  refine ⟨f,cf,range,atx,off,?_⟩
  erw [shortProbe,longProbe,probe_real _ _ _ _ cf,
    probe_real (second_count n m j) _ _ _ cf,Complex.ofReal_re,Complex.ofReal_re]
  exact h

def passesProbe (l n m j : ℕ) (b : ℝ) :=
  ∃ f : Links (spatial n m j) → ℝ, Continuous f ∧ (∀ y, f y ∈ Set.Icc (0:ℝ) 1) ∧
    b * CapSignal.part (regularGrid m) l n 1 j *
      (shortProbe n m j l (fun y => (f y : ℂ))).re <
      (longProbe n m j l (fun y => (f y : ℂ))).re

theorem passes_iff : passesProbe l n m j b ↔ wins l n m j b := by
  constructor
  · rintro ⟨f,cf,r,w⟩
    apply test_win n m j l (f:=fun y => (f y : ℂ)) (Complex.continuous_ofReal.comp cf)
    have e (x) : ‖(f x : ℂ)‖ = f x := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r x).1]
    simp only [absoluteProbe,e]
    exact w.trans_le (Complex.re_le_norm _)
  rintro ⟨x,v⟩
  obtain ⟨f,c,r,_,_,w⟩ := in_neighborhood n m j l isOpen_univ (Set.mem_univ x) v
  exact ⟨f,c,r,w⟩

theorem soft_rank :
    (∃ b : ℝ, 0 < b ∧ ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop, passesProbe l n m j b) ↔
      ∃ r, ThermalBound.Scalar l r := by
  simp only [passes_iff,← finite_iff,anchored,frequentWalls]

#print axioms in_neighborhood
#print axioms passes_iff
#print axioms soft_rank

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
