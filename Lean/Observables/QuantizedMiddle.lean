import QuantizedEnds

/-!
# Joint transfer products at the stationary plateau
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Quantized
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
open Quantize (Pairs Table)
variable {o : Fin m}

lemma room (h : Short (third c) x) (y : StateWord) :
    ∀ᶠ n in atTop, InfiniteBox.Fits (placedTwo (slide c n) (third n) x y) ((large n:ℝ)/3) := by
  filter_upwards [Crossing.fit (bundle h y),eventually_ge_atTop c] with n k i
  rw [slide,geometry i,stacked h,big_side]
  simpa only [advance,bundle,NNReal.coe_natCast] using k (n-c) (by omega)

lemma ready (h : ∀ i, Short (third c) (Z i)) (W : Fin m → StateWord) :
    ∀ᶠ n in atTop, Ready (large n) (slide c n) (third n) W Z := by
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((room (h i.2) (W i.1)).and (room (h j.2) (W j.1))).mono fun _ p => p.1.clear p.2

variable [CompleteSpace E]

def middle (A : CommonTime.Flow E) (φ : StateWord → E)
    (h : ∀ i, Short c (Z i)) (W : Fin m → StateWord) : Table m :=
  fun i j => ⟪vacuumPart A (φ (bundle (h j.2) (W j.1))),
    vacuumPart A (φ (bundle (h i.2) (W i.1)))⟫_ℂ

lemma middle_limit (p : Scalar l r) (a : Theory l A φ)
    (h : ∀ i, Short (third c) (Z i)) (W : Fin m → StateWord) (i j : Pairs m) :
    Tendsto (fun n => jointFixed l (large n) (slide c n) (third n) W Z i j)
      atTop (𝓝 (middle A φ h W i j)) := by
  have u : Tendsto (fun n => n-c) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (b+c)).mono fun _ _ => by omega
  have k : ∀ᶠ n in atTop, n-c ≤ n := .of_forall fun _ => Nat.sub_le ..
  refine (Crossing.plateau p a (bundle (h i.2) (W i.1)) (bundle (h j.2) (W j.1)) u u k k).congr' ?_
  filter_upwards [eventually_ge_atTop c] with n b
  rw [jointFixed,slide,geometry b,big_side,stacked (h i.2),stacked (h j.2)]
  simp only [Crossing.readAt,Crossing.entry,FourStrip.pairValue,advance,NNReal.coe_natCast,bundle]

#print axioms room
#print axioms ready
#print axioms middle_limit

end YMCS.Marked.InfiniteBox.Quantized
