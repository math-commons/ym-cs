import CloverReduced
import CellCoordinatesRP

/-! Identify time reflection of the full clover with the actual Wilson
reflection on link-cut patches. The time axis is coordinate 2. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

def reflectSite (x : Site N) := rev (mirror 2 x)
def reflectField (U : Field N) := rotateLinks 2 (pull U)

lemma space (U : Field N) (x : Site N) {i : Axis} (h : i ≠ 2) :
    reflectField U (x,i) = U (reflectSite x,i) := by
  have a : start (root 2 x i) i = reflectSite x := by
    rw [← advance_rev,root_step 2 h]
    rfl
  simp [reflectField,rotateLinks,rolled,maybeInv,h,pull,rearrange,a]

lemma time (U : Field N) (x : Site N) :
    reflectField U (x,2) = (U (reflectSite x - Pi.single 2 1,2))⁻¹ := by
  simp [reflectField,rotateLinks,rolled,maybeInv,pull,rearrange,root_stays,start,reflectSite]

theorem reflected_Q (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N) (U : Field N) :
    Q a β k m p x (reflectField U) = parity 2 p * Q a β k m p (reflectSite x) U := by
  rw [reflectField,Q_mirror,Q,Q,Y_rev]
  rfl

def top (r : ℕ) (j : Fin (r+1)) : Fin (r+1+r+1) := ⟨j.val,by omega⟩
def bot (r : ℕ) (j : Fin (r+1)) : Fin (r+1+r+1) := ⟨r+1+j.rev.val,by omega⟩
def topBond (r : ℕ) (j : Fin r) : Fin (r+1+r+1) := ⟨j.val,by omega⟩
def botBond (r : ℕ) (j : Fin r) : Fin (r+1+r+1) := ⟨r+1+j.rev.val,by omega⟩

variable (e : (N 2).val = r+1+r+1)

lemma turn_clock (s t : Fin (r+1+r+1)) (d : ℕ)
    (h : s.val+t.val+d = (N 2).val) :
    -clock e s - d = clock e t := by
  have a := congrArg (Nat.cast : ℕ → ZMod (N 2).val) h
  have q (j) : (↑(j:Fin (r+1+r+1)).val : ZMod (N 2).val) = clock e j := by
    rw [← clock_val e j,ZMod.natCast_zmod_val]
  rw [Nat.cast_add,Nat.cast_add,q,q,ZMod.natCast_self] at a
  linear_combination -a

lemma turn_point (x : Base N) (j : Fin (r+1)) :
    reflectSite (point e (x,top r j)) = point e (x,bot r j) := by
  have q := turn_clock e (top r j) (bot r j) 1 (by
    simp only [top,bot,Fin.val_rev]
    omega)
  rw [Nat.cast_one] at q
  funext i
  fin_cases i <;> simp [reflectSite,rev,mirror,point,Bridge.Plane.join]
  · exact (show ∀ z : ZMod (N 0).val, -(-z-1)-1=z by intro z; abel) x.1
  · exact (show ∀ z : ZMod (N 1).val, -(-z-1)-1=z by intro z; abel) x.2
  exact q

lemma turn_bond (x : Base N) (j : Fin r) :
    reflectSite (point e (x,topBond r j)) - Pi.single 2 1 = point e (x,botBond r j) := by
  have q := turn_clock e (topBond r j) (botBond r j) 2 (by
    simp only [topBond,botBond,Fin.val_rev]
    omega)
  rw [Nat.cast_ofNat,show (2 : ZMod (N 2).val) = 1+1 by norm_num,← sub_sub] at q
  funext i
  fin_cases i <;> simp [reflectSite,rev,mirror,point,Bridge.Plane.join,q]

theorem patch_reflection (U : Field N) : early e (reflectField U) = late e U := by
  apply Prod.ext
  · funext j a
    change reflectField U (point e (a.1,top r j),a.2.castSucc) =
      U (point e (a.1,bot r j),a.2.castSucc)
    rw [space _ _ (Fin.castSucc_ne_last a.2 : a.2.castSucc ≠ (2:Axis)),turn_point]
  funext j x
  change reflectField U (point e (x,topBond r j),2) =
    (U (point e (x,botBond r j),2))⁻¹
  rw [time,turn_bond]

end LinkRP

end YMCS.Marked
end
