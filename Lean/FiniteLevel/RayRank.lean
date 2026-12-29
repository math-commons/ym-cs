import RayBox
/-!
# Uniform slack below total variance is equivalent to finite thermal rank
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

variable {l : ℕ} {b : ℝ}

def lowVariance (l n m j : ℕ) (b : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : TopologicalSpace I)
    (_ : DiscreteTopology I) (_ : MeasurableSpace I) (_ : BorelSpace I)
    (F : AllMat (Row (spatial n m j)) → Mat I) (h : Amplifies (fun z => z^l) F),
    (columns n m j h).concentrated (indexLaw n m j I)
      ((1-b) * CapSignal.part (regularGrid m) l n 1 j ^ 2)

theorem low_iff : lowVariance l n m j b ↔
    b * CapSignal.part (regularGrid m) l n 1 j ^ 2 < CapSignal.part (regularGrid m) l n 2 j := by
  constructor
  · rintro ⟨I,f,d,t,o,v,p,F,h,a⟩
    exact (columns_iff n m j h b).mp a
  intro a
  obtain ⟨I,f,d,c,H,h,_⟩ := unpaired (filled (Row (spatial n m j))) l
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  letI : MeasurableSpace I := borel I
  letI : BorelSpace I := ⟨rfl⟩
  exact ⟨I,f,d,inferInstance,inferInstance,inferInstance,inferInstance,H,h,
    (columns_iff n m j h b).mpr a⟩

def slack (l : ℕ) :=
  ∃ b : ℝ, 0 < b ∧ ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop, lowVariance l n m j b

theorem slack_iff : slack l ↔ CapSignal.bounded l := by
  constructor
  · rintro ⟨b,p,v⟩
    refine anchored_iff.mp ⟨b,p,v.mono ?_⟩
    rintro n ⟨m,y⟩
    exact ⟨m,y.mono fun j h => find_win n m j l ((low_iff n m j).mp h)⟩
  rintro ⟨C,v⟩
  refine ⟨1/(|C|+1),by positivity,v.mono ?_⟩
  rintro n ⟨m,y⟩
  refine ⟨m,(y.and_eventually (part_positive _ (grid_even m) l n 2)).mono ?_⟩
  intro j t
  apply (low_iff n m j).mpr
  rw [one_div,inv_mul_lt_iff₀ (by positivity)]
  exact lt_of_le_of_lt t.1 (mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (le_abs_self C) (lt_add_one _)) t.2)

theorem slack_rank : slack l ↔ ∃ r, ThermalBound.Scalar l r := slack_iff.trans bounded_iff

theorem slack.plane (v : slack l) : InfiniteBox.Constructed l :=
  (slack_iff.mp v).plane

open InfiniteBox.FiniteRead.Fusion
theorem slack.gap {c : Free.Span} (v : slack l) (z : Signal l c) : ∃ r, GapAt l r :=
  (slack_iff.mp v).gap z

#print axioms low_iff
#print axioms slack_iff
#print axioms slack_rank
#print axioms slack.plane
#print axioms slack.gap

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
