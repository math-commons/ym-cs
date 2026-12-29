import FourStripEstimate

/-!
# Reading the two end probes and the adjacent pair in the positive half
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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

open Sewing (move_point)
variable {A : Fin m → Site (rect a b r r)}
  {B : Fin m → Site (rect a b v v)} {C : Fin m → Site (rect a b t t)}

lemma at_front (e : v = r+1+s) (h : ∀ j, Together (A j) (B j))
    (g : ∀ j, margin r 2 (A j)) (w : Mesh 1) (l : ℕ) (P : Plan m)
    (U : Field (rect a b v v)) :
    earlyPart e (inset w l P A) (start U) = entry w l P B U := by
  rw [earlyPart,CrossTrace.join,mul_one]
  unfold inset entry
  exact prod_congr rfl fun j _ => congrArg
    (fun y => (y - center (beta 1 w.a) l w.ref (P.labels j))/(w.a:ℂ)^3)
    (matched e (h j) (g j) U (beta 1 w.a) (P.labels j))

lemma right_shift (o : t = n+1+r) (U : Field (rect a b t t)) :
    Strip.right (X:=_) (G:=_) o (start U) =
      Strip.left (m:=r) (n:=n) (by omega) (start (slide (Sewing.atTime _ (n+1)) U)) := by
  let q := count a b t t
  apply Prod.ext
  · funext j x
    exact congrArg (fun z => U (z,x.2.castSucc))
      (move_point q x.1 (n+1) ⟨j.val,by omega⟩ ⟨n+1+j.val,by omega⟩ rfl)
  funext j x
  exact congrArg (fun z => U (z,2))
    (move_point q x (n+1) ⟨j.val,by omega⟩ ⟨n+1+j.val,by omega⟩ rfl)

lemma at_back (o : t = n+1+r) (h : ∀ j, Together (A j) (C j))
    (g : ∀ j, margin r 2 (A j)) (w : Mesh 1) (l : ℕ) (P : Plan m)
    (U : Field (rect a b t t)) :
    latePart o (inset w l P A) (start U) =
    entry w l P (fun j => C j + Sewing.atTime _ (n+1)) U := by
  change 1 * inset w l P A (Strip.right o (start U)) = _
  rw [one_mul,right_shift (a:=a) (b:=b) (t:=t) (r:=r) (n:=n) o]
  unfold inset entry
  refine prod_congr rfl fun j _ => ?_
  have v := matched (s:=n) (r:=r) (t:=t) (a:=a) (b:=b) (by omega) (h j) (g j) (slide (Sewing.atTime _ (n+1)) U)
    (beta 1 w.a) (P.labels j)
  rw [Y_slide] at v
  exact congrArg (fun y => (y - center (beta 1 w.a) l w.ref (P.labels j))/(w.a:ℂ)^3) v

#print axioms at_front
#print axioms right_shift
#print axioms at_back

end YMCS.Marked.InfiniteBox.FourStrip
