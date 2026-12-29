import DoubleGibbs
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

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

variable (a : Double M N)

/-- Change the bit in the fiber of a site. The characterization
below makes this independent of any labeling of the two sheets. -/
def Double.sitePair : Gibbs.Pairing a.project := by
  let e := a.equiv.choose
  have h : ∀ y, (e y).1 = a.project y := a.equiv.choose_spec
  let f := fun i => e.symm ((e i).1, !(e i).2)
  refine ⟨f,fun x => ⟨placeSheet N x false,a.back _ _⟩,?_,?_⟩
  · intro i q
    have u := congrArg (fun y => (e y).2) q
    simp [f] at u
  intro i j
  rw [← h,← h]
  constructor
  · intro u
    by_cases w : (e i).2 = (e j).2
    · exact .inl (e.injective (Prod.ext u w))
    right
    apply e.injective
    rw [show f j = e.symm ((e j).1, !(e j).2) from rfl,Equiv.apply_symm_apply]
    refine Prod.ext u ?_
    change (e i).2 = !(e j).2
    revert w
    cases (e i).2 <;> cases (e j).2 <;> decide
  rintro (rfl|rfl)
  · rfl
  simp [f]

def Double.turn : Site N ≃ Site N where
  toFun := a.sitePair.swap
  invFun := a.sitePair.swap
  left_inv := a.sitePair.twice
  right_inv := a.sitePair.twice

lemma Double.turn_same (y : Site N) : a.project (a.turn y) = a.project y :=
  a.sitePair.same y

lemma Double.turn_other (y : Site N) : a.turn y ≠ y :=
  a.sitePair.other y

lemma Double.turn_unique {y z : Site N} (h : a.project z = a.project y) (n : z ≠ y) :
    z = a.turn y := ((a.sitePair.fiber z y).mp h).resolve_left n

lemma Double.turn_move (y : Site N) (z : Offset) :
    a.turn (atOffset y z) = atOffset (a.turn y) z := by
  symm
  apply a.turn_unique
  · rw [a.moves,a.moves,a.turn_same]
  · intro e
    apply a.turn_other y
    funext i
    exact add_right_cancel (congrFun e i)

lemma Double.turn_corner (y : Site N) :
    (a.finer l).turn (Cells.start l y) = Cells.start l (a.turn y) := by
  symm
  apply (a.finer l).turn_unique
  · rw [a.corner,a.corner,a.turn_same]
  exact fun e => a.turn_other y (by
    have h := congrArg (Cells.parent l N) e
    rwa [parent_start,parent_start] at h)

def Double.roll (V : Field N) : Field N := fun e => V (a.turn e.1,e.2)

lemma Double.roll_copy (U : Field M) : a.roll (a.copy U) = a.copy U := by
  funext e
  simp only [Double.copy,Double.roll,a.turn_same]

lemma Double.roll_local (V : Field N) (y : Site N) :
    Same (a.turn y) y V (a.roll V) := by
  intro z i
  simp only [Double.roll,a.turn_move]

lemma Double.roll_step (y : Site N) (i : Axis) :
    a.turn (Torus.step y i) = Torus.step (a.turn y) i := by
  simpa only [at_next,at_zero] using a.turn_move y (0 + e i)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
