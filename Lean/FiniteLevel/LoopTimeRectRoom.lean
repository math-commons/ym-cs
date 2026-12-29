import LoopTimeRectSites
/-!
# Support of the reflected clover block in rectangular strips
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rectangle
variable {i : Box} {f g : Obs i} {d k m q : ℤ}

open Corridor (Sites reflected)
variable {n : ℕ} {Z : Sites n}

def Room (Z : Sites n) (m : ℤ) := ∀ j, 5 ≤ Z j 2 ∧ Z j 2 + 5 ≤ m
def quarter (i : Box) := length i / 2

lemma look_safe (l : ℕ) (P : Plan n)
    (p : ∀ j, 2 ≤ Z j 2 ∧ Z j 2 + 4 ≤ length i) : Safe (look l i P Z) := by
  refine ⟨InfiniteBox.entry_cont ..,InfiniteBox.entry_early (split i) ?_ _ _ _⟩
  intro j
  have h := p j
  have w : (Z j 2:ℤ) < (↑(i.shape 2).val:ℤ) := by rw [size]; omega
  have e := ZMod.val_intCast (n:=(i.shape 2).val) (Z j 2)
  rw [Int.emod_eq_of_lt (by omega) w] at e
  change 2 ≤ (↑(Z j 2):Stamp (i.shape)).val ∧
    (↑(Z j 2):Stamp (i.shape)).val + 2 < half i
  unfold length at h
  omega

lemma Room.offset_minus (p : Room Z m) (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 0) :
    ∀ j, 4 ≤ Corridor.offset d Z j 2 ∧ Corridor.offset d Z j 2 + 4 ≤ m := by
  intro j
  have h := p j
  simp only [Corridor.offset,if_true]
  omega

lemma Room.forwards (p : Room Z m) (a : m ≤ quarter i) (s : 0 ≤ d) (r : d ≤ quarter i)
    (l : ℕ) (P : Plan n) : Safe (tr d (look l i P Z)) := by
  rw [look_tr]
  apply look_safe
  intro j
  have y := p j
  simp only [Corridor.offset,if_true]
  unfold quarter at a r
  omega

lemma Room.backwards (p : Room Z m) (a : m ≤ quarter i) (l : ℕ) (P : Plan n) :
    Safe (tr (-quarter i) (twin (tr (quarter i) (look l i P Z)))) := by
  rw [twin,flip_tr,tr_mul,tr_tr,tr_tr,neg_add_cancel,tr_zero,← tr_period (-quarter i + -quarter i),
    look_flip,tr_smul,look_tr]
  refine safe_mul (safe_smul _ (look_safe _ _ ?_)) (look_safe _ _ ?_)
  · intro j
    have h := p j
    simp only [Corridor.offset,reflected,if_true]
    unfold quarter at a ⊢
    omega
  intro j
  have h := p j
  unfold quarter at a
  omega

lemma twin_safe (l : ℕ) (P : Plan n)
    (p : ∀ j, 4 ≤ Z j 2 ∧ Z j 2 + 4 ≤ m)
    (s : m ≤ d) (r : d ≤ length i - m) :
    Safe (tr d (twin (look l i P Z))) := by
  rw [look_twin,tr_smul,look_tr]
  apply safe_smul
  apply look_safe
  intro j
  induction j using Fin.addCases with
  | left j =>
    have h := p j
    simp only [Corridor.offset,Corridor.twice,Fin.append_left,if_true]
    omega
  | right j =>
    have h := p j
    simp only [Corridor.offset,Corridor.twice,Fin.append_right,reflected,if_true]
    omega


end Rectangle
end Mixed

#print axioms Mixed.Rectangle.look_safe
#print axioms Mixed.Rectangle.Room.offset_minus
#print axioms Mixed.Rectangle.Room.forwards
#print axioms Mixed.Rectangle.Room.backwards
#print axioms Mixed.Rectangle.twin_safe

end YMCS.Torus.WilsonLoop.Time
