import FourStripDimension
import PairTower
import InertiaWeights

/-!
# Spatial products of two arbitrary words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]

def Apart (x y : StateWord) (L : ℝ) := ∀ i j, y.data.pos j 0 < x.data.pos i 0 + L

lemma apart (x y : StateWord) : ∀ᶠ L in atTop, Apart x y L := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [eventually_gt_atTop (y.data.pos j 0-x.data.pos i 0)] with L h
  linarith

lemma upper_join {L : ℝ} (h : Apart x y L) :
    Upper (Space.joined x.data y.data (axis 0 L)) := by
  constructor
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    all_goals simp only [Space.joined,Fin.append_left,Fin.append_right]
    · exact fun e => congrArg _ (x.upper.1 (add_right_cancel e))
    · intro e
      have w := congrFun e 0
      simp only [shift,axis,if_true] at w
      exact ((h _ _).ne w.symm).elim
    · intro e
      have w := congrFun e 0
      simp only [shift,axis,if_true] at w
      exact ((h _ _).ne w).elim
    exact fun e => congrArg _ (y.upper.1 e)
  intro j
  induction j using Fin.addCases with
  | left i =>
    simpa only [Space.joined,Fin.append_left,shift,axis,show (2:Axis) ≠ 0 by decide,
      ↓reduceIte,add_zero] using! x.upper.2 i
  | right i =>
    simpa only [Space.joined,Fin.append_right] using! y.upper.2 i

def merge (x y : StateWord) (L : ℝ) : StateWord :=
  if h : Apart x y L then ⟨_,_,upper_join h⟩ else empty

lemma merge_rel (x y : StateWord) :
    ∀ᶠ L in atTop, FourStrip.Rel (merge x y L).data (Space.joined x.data y.data (axis 0 L)) := by
  filter_upwards [apart x y] with L h
  rw [merge,dif_pos h]
  exact FourStrip.Rel.refl _

lemma height (x : StateWord) : ∀ᶠ c in atTop, Short c x := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)/3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  exact eventually_all.mpr fun i => t.eventually (eventually_gt_atTop _)

lemma room (x : StateWord) : ∃ c, 0 < c ∧ Short c x :=
  ((eventually_gt_atTop 0).and (height x)).exists

#print axioms apart
#print axioms upper_join
#print axioms merge_rel
#print axioms height
#print axioms room

end YMCS.Marked.InfiniteBox.Multiples
