import CornerPlane
import SelectedSchedule

/-!
# Separate two positive-time words along either spatial coordinate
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
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}

variable {k : Axis} {T₀ : ℝ}

def ApartAt (k : Axis) (x y : StateWord) (L : ℝ) := ∀ i j, y.data.pos j k < x.data.pos i k + L

lemma apart_at (k : Axis) (x y : StateWord) : ∀ᶠ L in atTop, ApartAt k x y L := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [eventually_gt_atTop (y.data.pos j k-x.data.pos i k)] with L h
  linarith

lemma upper_along (v : k ≠ 2) {L : ℝ} (h : ApartAt k x y L) :
    Upper (Space.joined x.data y.data (axis k L)) := by
  constructor
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    all_goals simp only [Space.joined,Fin.append_left,Fin.append_right]
    · exact fun e => congrArg _ (x.upper.1 (add_right_cancel e))
    · intro e
      have w := congrFun e k
      simp only [shift,axis,if_true] at w
      exact ((h _ _).ne w.symm).elim
    · intro e
      have w := congrFun e k
      simp only [shift,axis,if_true] at w
      exact ((h _ _).ne w).elim
    exact fun e => congrArg _ (y.upper.1 e)
  intro j
  induction j using Fin.addCases with
  | left i =>
    simpa only [Space.joined,Fin.append_left,shift,axis,Ne.symm v,
      ↓reduceIte,add_zero] using! x.upper.2 i
  | right i =>
    simpa only [Space.joined,Fin.append_right] using! y.upper.2 i

def along (k : Axis) (x y : StateWord) (L : ℝ) : StateWord :=
  if h : Upper (Space.joined x.data y.data (axis k L)) then ⟨_,_,h⟩ else empty

lemma along_rel (v : k ≠ 2) (x y : StateWord) :
    ∀ᶠ L in atTop, FourStrip.Rel (along k x y L).data (Space.joined x.data y.data (axis k L)) := by
  filter_upwards [apart_at k x y] with L h
  rw [along,dif_pos (upper_along v h)]
  exact FourStrip.Rel.refl _

#print axioms apart_at
#print axioms upper_along
#print axioms along_rel

end YMCS.Marked.InfiniteBox.Multiples
