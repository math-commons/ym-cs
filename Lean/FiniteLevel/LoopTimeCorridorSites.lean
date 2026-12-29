import LoopTimeCorridorFrame
/-!
# Clover products with integer sites and exact site reflection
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

namespace Corridor
variable {i : Index} {f g : Obs i} {d k m q : ℤ}

abbrev Sites (n : ℕ) := Fin n → Axis → ℤ

variable {n : ℕ}

def look (l : ℕ) (i : Index) (P : Plan n) (Z : Sites n) : Obs i :=
  entry i.2 l P (fun j r => Z j r)

def offset (d : ℤ) (Z : Sites n) : Sites n :=
  fun j r => Z j r + if r = 2 then d else 0

def reflected (Z : Sites n) : Sites n :=
  fun j r => if r = 2 then - Z j r else Z j r

def twice (Z : Sites n) : Sites (n+n) := Fin.append Z (reflected Z)

lemma look_tr (l : ℕ) (i : Index) (P : Plan n) (Z : Sites n) (d : ℤ) :
    tr d (look l i P Z) = look l i P (offset d Z) := by
  funext U
  unfold look tr entry shiftBy
  apply prod_congr rfl
  intro j _
  have h : (fun k => (offset d Z j k : ZMod (Bath.volume i k).val)) =
      Rigid.addr (Plane.join 0 d) (fun k => (Z j k : ZMod (Bath.volume i k).val)) := by
    change _ = (fun k => (Z j k : ZMod (Bath.volume i k).val)) + Plane.join 0 d
    funext k
    fin_cases k <;> simp [offset,Plane.join]
    · rfl
    · rfl
    · exact Int.cast_add _ _
  dsimp only
  rw [Q,Q,Y_slide,h]

lemma look_flip (l : ℕ) (i : Index) (P : Plan n) (Z : Sites n) :
    flip (look l i P Z) = InfiniteBox.sign P • look l i P (reflected Z) := by
  funext U
  rw [flip,mirror_link]
  have a : (-1:Stamp (Bath.volume i)) = ((-1:ℤ):Stamp (Bath.volume i)) := by simp
  rw [a]
  change conj (tr (-1) (look l i P Z) (LinkRP.reflectField U)) = _
  rw [look_tr,Pi.smul_apply,smul_eq_mul,look,look,InfiniteBox.entry_star]
  refine congrArg (_ * ·) (congrArg (fun x => entry i.2 l P x U) ?_)
  funext j r
  by_cases h : r = 2
  · subst r
    change -(↑(offset (-1) Z j 2) : Stamp (Bath.volume i)) - 1 = _
    simp only [offset,reflected,if_true,Int.cast_add,Int.cast_neg,Int.cast_one]
    abel
  rw [Function.comp_apply,LinkRP.reflected_space _ h]
  simp [offset,reflected,h]

lemma look_twin (l : ℕ) (i : Index) (P : Plan n) (Z : Sites n) :
    twin (look l i P Z) = InfiniteBox.sign P • look l i (InfiniteBox.pair P P) (twice Z) := by
  rw [twin,look_flip]
  funext U
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,look,entry,Fin.prod_univ_add,twice,
    InfiniteBox.pair,Fin.append_left,Fin.append_right]
  ring

lemma tr_smul (u : ℂ) (d : ℤ) (f : Obs i) :
    tr d (u • f) = u • tr d f := rfl

lemma safe_smul (u : ℂ) (p : Safe f) : Safe (u • f) :=
  ⟨continuous_const.mul p.1,fun U => congrArg (u * ·) (p.2 U)⟩

end Corridor
end Mixed

#print axioms Mixed.Corridor.look_tr
#print axioms Mixed.Corridor.look_flip
#print axioms Mixed.Corridor.look_twin
#print axioms Mixed.Corridor.tr_smul
#print axioms Mixed.Corridor.safe_smul

end YMCS.Torus.WilsonLoop.Time
