import TwinPreserve
/-!
# Recovering the ordered slot and root of a dilated link
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Axes
open YMCS.TreeQuotient (segment)
open Prediction YMCS.LatticePaths
variable {x : Site N} {i : Axis}

def alongAt (l : ℕ+) (x : Site N) (i : Axis) (m : ℕ) :=
  Cells.start l x + m • d (Cells.fine l N) i

lemma digit (x : Site N) (i : Axis) {m : ℕ} (h : m < l.val) :
    (alongAt l x i m i).val = l.val * (x i).val + m := by
  have a := Nat.mul_le_mul_left l.val (Nat.succ_le_of_lt (ZMod.val_lt (x i)))
  rw [Nat.mul_succ] at a
  have e := (Nat.add_lt_add_left h (l.val*(x i).val)).trans_le a
  simp only [alongAt,Pi.add_apply,Pi.smul_apply,d,Pi.single_eq_same,Cells.start]
  rw [nsmul_eq_mul,mul_one,← Nat.cast_add]
  exact ZMod.val_natCast_of_lt e

lemma index (x : Site N) (i : Axis) {m : ℕ} (h : m < l.val) :
    (alongAt l x i m i).val % l.val = m := by
  rw [digit x i h,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

lemma root (x : Site N) (i : Axis) {m : ℕ} (h : m < l.val) :
    Cells.parent l N (alongAt l x i m) = x := by
  funext j
  by_cases t : j = i
  · subst j
    change ((↑((alongAt l x i m i).val / l.val : ℕ)) : ZMod (N i).val) = x i
    have e : (alongAt l x i m i).val / l.val = (x i).val := by
      rw [digit x i h,add_comm]
      exact (Nat.add_mul_div_left m (x i).val l.property).trans
        ((congrArg (fun z => z + (x i).val) (Nat.div_eq_of_lt h)).trans (zero_add _))
    exact (congrArg (fun v : ℕ => (v : ZMod (N i).val)) e).trans (ZMod.natCast_zmod_val _)
  have a : alongAt l x i m j = Cells.start l x j := by
    simp only [alongAt,Pi.add_apply,Pi.smul_apply,d,Pi.single_eq_of_ne t,smul_zero,add_zero]
  change ((↑((alongAt l x i m j).val / l.val : ℕ)) : ZMod (N j).val) = x j
  rw [a]
  exact congrFun (Cells.parent_start (l:=l) x) j

def changeBy (l : ℕ+) (U : Field (Cells.fine l N)) (H : Field N) :
    Field (Cells.fine l N) :=
  fun e =>
    let z := Cells.parent l N e.1
    let n := (e.1 e.2).val % l.val
    (run U e.2 (Cells.start l z) n)⁻¹ * H (z,e.2)

lemma at_change (U : Field (Cells.fine l N)) (H : Field N)
    (x : Site N) (i : Axis) {m : ℕ} (h : m < l.val) :
    changeBy l U H (alongAt l x i m,i) =
      (run U i (Cells.start l x) m)⁻¹ * H (x,i) := by
  simp only [changeBy,index x i h,root x i h]

#print axioms at_change

end Axes

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
