import FourStripSites

/-!
# Matching both strips inside one large positive half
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

def stack (P : Plan m) (D : Plan n) : Plan (m+n) :=
  ⟨Fin.append P.labels D.labels,Fin.append P.pos D.pos⟩

lemma stack_entry (w : Mesh 1) (l : ℕ) (P : Plan m) (D : Plan n)
    (A : Fin m → Site N) (B : Fin n → Site N) (U : Field N) :
    entry w l (stack P D) (Fin.append A B) U = entry w l P A U * entry w l D B U := by
  simp [entry,stack,Fin.prod_univ_add]

variable {k : ℕ} {Q : Plan k}
variable {A : Fin m → Site (rect a b r r)} {B : Fin k → Site (rect a b r r)}
  {A' : Fin m → Site (rect a b u u)} {B' : Fin k → Site (rect a b u u)}

lemma first_sites (o : t = n+1+r) (q : u = t+1+v)
    (U : Field (rect a b u u)) :
    Strip.right o (Strip.left q (start U)) =
      Padding.segment (s:=n) (r:=r) (n:=v) (N:=rect a b u u) (by omega) (start U) := by
  apply Prod.ext
  · funext j x
    rfl
  funext j x
  rfl

lemma duo_sites (e : v = r+1+s) (o : t = n+1+r) (q : u = t+1+v)
    (h : ∀ j, Together (A j) (A' j)) (k : ∀ j, Together (B j) (B' j))
    (g : ∀ j, margin r 2 (A j)) (z : ∀ j, margin r 2 (B j))
    (w : Mesh 1) (l : ℕ) (P : Plan m) (U : Field (rect a b u u)) :
    CrossTrace.duo e o q (inset w l P A) (inset w l Q B) (start U) =
      entry w l (stack P Q) (Fin.append
        (fun j => A' j + Sewing.atTime _ (n+1)) (fun j => B' j + Sewing.atTime _ (t+1))) U := by
  simp only [CrossTrace.duo,earlyPart,latePart,CrossTrace.join,one_mul,mul_one,stack_entry]
  rw [first_sites o q]
  exact congrArg₂ (· * ·)
    (placed_inset (s:=n) (n:=v) (by omega) h g w l P U)
    (placed_inset (s:=t) (n:=s) (by omega) k z w l Q U)

#print axioms stack_entry
#print axioms first_sites
#print axioms duo_sites

end YMCS.Marked.InfiniteBox.FourStrip
