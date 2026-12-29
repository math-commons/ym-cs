import TimeInterior
import TimeCloverOrder
import CylinderInside

/-!
# An arbitrary insertion region and any positive empty time interval
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Interior
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

def Room (A B R : Beam) (P : Plan m) := Within ⟨A.size,B.size,A.pos,B.pos⟩ P R.size

lemma Room.clear (h : Room A B R P) (u : R.size < T) :
    Clear P (cell T A.size B.size) := by
  have t := R.pos.trans u
  refine ⟨fun i => ?_,fun j k y => ?_⟩
  · fin_cases i
    · exact A.pos
    · exact B.pos
    · exact t
  rcases h.2.1.1 j k y with b|⟨i,e,f⟩
  · refine ⟨2,fun z e => ?_⟩
    change P.pos j 2/T - P.pos k 2/T = (z:ℝ) at e
    rw [← sub_div,div_eq_iff t.ne'] at e
    have x := h.2.1.2 j
    have w := h.2.1.2 k
    rcases lt_trichotomy z 0 with a|a|a
    · have v : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
      linarith [mul_le_mul_of_nonneg_right v t.le,h.2.2 k]
    · subst z;simp at e;exact b (sub_eq_zero.mp e)
    have v : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    linarith [mul_le_mul_of_nonneg_right v t.le,h.2.2 j]
  refine ⟨i,?_⟩
  fin_cases i
  · exact f
  · exact f
  exact (e rfl).elim

def start (R : Beam) (w : Mesh 1) := R.len w + 2

lemma reach (R : Beam) : Stress.tracks Mesh.a BoxControl.fine (start R) R.size := by
  have e := R.reaches.add (BoxControl.shrinks.mul_const 2)
  rw [zero_mul,add_zero] at e
  unfold Stress.tracks start
  simp only [Nat.cast_add,Nat.cast_ofNat,mul_add]
  exact e

lemma twin_reach (R : Beam) :
    Stress.tracks Mesh.a BoxControl.fine (slots R.len) (2*R.size) := by
  have e := (R.reaches.add BoxControl.shrinks).const_mul 2
  rw [add_zero] at e
  refine e.congr fun w => ?_
  simp only [slots,LengthChange.side,Nat.cast_add,Nat.cast_one,id_eq]
  ring

def duplicate (R : Beam) : Beam :=
  ⟨slots R.len,fun _ => by unfold slots LengthChange.side;omega,
    2*R.size,mul_pos two_pos R.pos,twin_reach R⟩

#print axioms Room.clear
#print axioms reach
#print axioms twin_reach

end YMCS.Marked.InfiniteBox.Cylinder.Interior
