import FourStripStack

/-!
# The crossed four-word bound on the plane with the full stationary projection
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

variable [CompleteSpace E]

def exchange (A : CommonTime.Flow E) (φ : StateWord → E)
    (h : ∀ i, Short c (W i)) (g : ∀ i, Short c (Z i)) (i j : Idx m) : ℂ :=
  ⟪vacuumPart A (φ (bundle (h j.1) (Z j.2))),vacuumPart A (φ (bundle (g i.2) (W i.1)))⟫_ℂ

lemma swap_rescale (l : ℕ) (h : ∀ i, Short c (W i)) (g : ∀ i, Short c (Z i)) (i j : Idx m)
    (n : ℕ) :
    swapFixed l (large n) (3*n) (low c n) W Z i j =
    Crossing.readAt l (bundle (g i.2) (W i.1)) (bundle (h j.1) (Z j.2)) n n n := by
  rw [swapFixed,big_side,stacked (g i.2),stacked (h j.1)]
  simp only [Crossing.readAt,Crossing.entry,pairValue,advance,NNReal.coe_natCast,bundle]

lemma exchange_limit (p : Scalar l r) (a : Theory l A φ)
    (h : ∀ i, Short c (W i)) (g : ∀ i, Short c (Z i)) (i j : Idx m) :
    Tendsto (fun n => swapFixed l (large n) (3*n) (low c n) W Z i j) atTop
      (𝓝 (exchange A φ h g i j)) := by
  exact (Crossing.plateau p a (bundle (g i.2) (W i.1)) (bundle (h j.1) (Z j.2))
    tendsto_id tendsto_id (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl)).congr
      fun n => (swap_rescale l h g i j n).symm

theorem plane_bound (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (p : Theory l A φ) (k : 0 < c)
    (h : ∀ i, Short c (W i)) (g : ∀ i, Short c (Z i)) (M : Grid m) :
    Test M d (exchange A φ h g) (front l W) (back l c W) (front l Z) (back l c Z) := by
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  refine Test.limit (bill_limit a b v c)
    (D':=fun n => swapFixed l (large n) (3*n) (low c n) W Z) (exchange_limit s p h g)
    (first_limit s c W) (last_limit s h) (first_limit s c Z) (last_limit s g) ?_
  filter_upwards [sizes k,safe h,safe g,clean h g] with n u w z y
  exact fixed f u h g w z y M

#print axioms swap_rescale
#print axioms exchange_limit
#print axioms plane_bound

end YMCS.Marked.InfiniteBox.FourStrip
