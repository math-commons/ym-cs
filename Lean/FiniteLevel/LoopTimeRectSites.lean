import LoopTimeRectFrame
/-!
# Clover read and its reflected pair on the short period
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
variable {n : ℕ}

def look (l : ℕ) (i : Box) (P : Plan n) (Z : Sites n) : Obs i :=
  entry i.mesh l P (fun j r => Z j r)

lemma look_tr (l : ℕ) (i : Box) (P : Plan n) (Z : Sites n) (d : ℤ) :
    tr d (look l i P Z) = look l i P (Corridor.offset d Z) := by
  funext U
  unfold look tr entry shiftBy
  apply prod_congr rfl
  intro j _
  have h : (fun k => (Corridor.offset d Z j k : ZMod (i.shape k).val)) =
      Rigid.addr (Plane.join 0 d) (fun k => (Z j k : ZMod (i.shape k).val)) := by
    change _ = (fun k => (Z j k : ZMod (i.shape k).val)) + Plane.join 0 d
    funext k
    fin_cases k <;> simp [Corridor.offset,Plane.join]
    · rfl
    · rfl
    · exact Int.cast_add _ _
  dsimp only
  rw [Q,Q,Y_slide,h]

lemma look_flip (l : ℕ) (i : Box) (P : Plan n) (Z : Sites n) :
    flip (look l i P Z) = InfiniteBox.sign P • look l i P (reflected Z) := by
  funext U
  rw [flip,mirror_link]
  have a : (-1:Stamp (i.shape)) = ((-1:ℤ):Stamp (i.shape)) := by simp
  rw [a]
  change conj (tr (-1) (look l i P Z) (LinkRP.reflectField U)) = _
  rw [look_tr,Pi.smul_apply,smul_eq_mul,look,look,InfiniteBox.entry_star]
  refine congrArg (_ * ·) (congrArg (fun x => entry i.mesh l P x U) ?_)
  funext j r
  by_cases h : r = 2
  · subst r
    change -(↑(Corridor.offset (-1) Z j 2) : Stamp (i.shape)) - 1 = _
    simp only [Corridor.offset,reflected,if_true,Int.cast_add,Int.cast_neg,Int.cast_one]
    abel
  rw [Function.comp_apply,LinkRP.reflected_space _ h]
  simp [Corridor.offset,reflected,h]

lemma look_twin (l : ℕ) (i : Box) (P : Plan n) (Z : Sites n) :
    twin (look l i P Z) = InfiniteBox.sign P • look l i (InfiniteBox.pair P P) (Corridor.twice Z) := by
  rw [twin,look_flip]
  funext U
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,look,entry,Fin.prod_univ_add,Corridor.twice,
    InfiniteBox.pair,Fin.append_left,Fin.append_right]
  ring

lemma tr_smul (u : ℂ) (d : ℤ) (f : Obs i) :
    tr d (u • f) = u • tr d f := rfl

lemma safe_smul (u : ℂ) (p : Safe f) : Safe (u • f) :=
  ⟨continuous_const.mul p.1,fun U => congrArg (u * ·) (p.2 U)⟩


end Rectangle
end Mixed

#print axioms Mixed.Rectangle.look_tr
#print axioms Mixed.Rectangle.look_flip
#print axioms Mixed.Rectangle.look_twin
#print axioms Mixed.Rectangle.tr_smul
#print axioms Mixed.Rectangle.safe_smul

end YMCS.Torus.WilsonLoop.Time
