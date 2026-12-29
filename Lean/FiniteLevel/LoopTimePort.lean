import LoopTimeUnitFacts
import InfiniteCloverGap
/-!
# Wilson histories as continuous reads on a thermal transfer strip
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

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {a b c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

def tap (r : ℕ) (i : ℤ) : Fin (r+1) := ⟨i.toNat % (r+1),Nat.mod_lt _ (by omega)⟩

def fit (r : ℕ) (w : Tape ℤ) : Prop := ∀ x ∈ w, 0 ≤ x.1 ∧ x.1 ≤ r

lemma tap_value {i : ℤ} (h : 0 ≤ i ∧ i ≤ r) : ((tap r i).val : ℤ) = i := by
  dsimp only [tap]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def strip (r : ℕ) (C : ℕ → Spatial (rect a b t t)) (w : Tape ℤ) (U : Port a b r) :=
  (w.map fun x => (C x.2).eval (U.1 (tap r x.1))).prod

variable (C : ℕ → Spatial (rect a b t t))

lemma strip_cont (r : ℕ) (w : Tape ℤ) : Continuous (strip r C w) := by
  induction w with
  | nil => exact continuous_const
  | cons x w ih =>
    have p : Continuous (fun U : Port a b r => U.1 (tap r x.1)) := by fun_prop
    exact ((C x.2).cont.comp p).mul ih

lemma clock_short (e : (N 2).val = r+1) (i : Fin (r+1)) (U : Field N) :
    Plane.links e U i = slice ((i.val:ℤ):Stamp N) U := by
  have k : Plane.clock e i = ((i.val:ℤ):Stamp N) := by
    apply ZMod.val_injective
    have p := ZMod.val_intCast (n:=(N 2).val) (i.val:ℤ)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at p
    rw [Plane.clock_val]
    exact_mod_cast p.symm
  funext x
  change U (Plane.join x.1 (Plane.clock e i),x.2.castSucc) =
    U (Plane.join x.1 ((i.val:ℤ):Stamp N),x.2.castSucc)
  rw [k]

lemma strip_shift (e : t = s+1+(r+1+n)) (w : Tape ℤ) (h : fit r w)
    (U : Field (rect a b t t)) :
    strip r C w (Padding.segment (N:=rect a b t t) e
      (Plane.early (LengthChange.count a b t t) U)) =
      read C (move (s+1:ℕ) w) U := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    let j : Fin (t+1+t+1) := ⟨s+1+(tap r x.1).val,by have := (tap r x.1).isLt; omega⟩
    have p : (j.val : ℤ) = x.1+(↑(s+1:ℕ):ℤ) := by
      dsimp only [j]
      push_cast
      rw [tap_value (h x List.mem_cons_self)]
      ring
    rw [move,retime_cons,read_cons]
    change (C x.2).eval (Plane.links (LengthChange.count a b t t) U j) *
      strip r C w _ = _ * _
    rw [clock_short,p,ih (fun z u => h z (List.mem_cons_of_mem _ u))]
    rfl

end Bath

#print axioms Bath.tap_value
#print axioms Bath.strip_cont
#print axioms Bath.clock_short
#print axioms Bath.strip_shift

end YMCS.Torus.WilsonLoop.Time
