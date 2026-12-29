import QuantizedFixed

/-!
# Commensurate lengths and their bulk-free prices on growing boxes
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

def third (n : ℕ) := 3*n+1
def twice (n : ℕ) := third n + third n
def slide (c n : ℕ) := 3*(n-c)

lemma parts (c : ℕ) :
    ∀ᶠ n in atTop, Sizes (large n) (third c) (slide c n) (third n) (twice n) := by
  filter_upwards [eventually_gt_atTop c] with n i
  unfold slide twice third large
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

lemma shortBox : Usable third := .of_forall fun n => by unfold third large;omega
lemma longBox : Usable twice := .of_forall fun n => by unfold twice third large;omega

def smallBill (F : Period → ℝ) (n : ℕ) :=
  bill F (large n) (large n) (third n) (twice n)
def bigBill (F : Period → ℝ) (n : ℕ) :=
  bill F (large n) (large n) (twice n) (large n)

lemma small_limit (a : Fast (Stress.rect F₀) z d (pref d) μ) (p : 0 < d) (v : 0 < μ) :
    Tendsto (smallBill F₀) atTop (𝓝 (d:ℝ)) := by
  have g : (d:ℝ) ≠ 0 := by positivity
  have h := ((shortBox.weight_limit a v).mul (shortBox.weight_limit a v)).div
    (longBox.weight_limit a v) g
  rw [mul_div_cancel_right₀ _ g] at h
  refine h.congr fun n => ?_
  rw [smallBill,bill_ratio _ _ _ (by unfold twice;omega : third n ≤ twice n) z,
    show twice n - third n = third n by unfold twice;omega]
  rfl

lemma big_limit (a : Fast (Stress.rect F₀) z d (pref d) μ) (p : 0 < d) (v : 0 < μ) :
    Tendsto (bigBill F₀) atTop (𝓝 (d:ℝ)) := by
  have g : (d:ℝ) ≠ 0 := by positivity
  have h := ((longBox.weight_limit a v).mul (shortBox.weight_limit a v)).div
    (usable_large.weight_limit a v) g
  rw [mul_div_cancel_right₀ _ g] at h
  refine h.congr fun n => ?_
  rw [bigBill,bill_ratio _ _ _ (by unfold twice third large;omega : twice n ≤ large n) z,
    show large n - twice n = third n by unfold twice third large;omega]
  rfl

#print axioms parts
#print axioms shortBox
#print axioms longBox
#print axioms small_limit
#print axioms big_limit

end YMCS.Marked.InfiniteBox.Quantized
