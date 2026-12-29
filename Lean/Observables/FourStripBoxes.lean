import FourStripTurn

/-!
# Macroscopic displacement, two comparable end boxes and fixed local width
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

def low (c n : ℕ) := 3*n+c
def high (c n : ℕ) := large n - low c n

def Usable (x : ℕ → ℕ) := ∀ᶠ n in atTop, 3*n ≤ x n ∧ x n ≤ large n

lemma sizes (p : 0 < c) :
    ∀ᶠ n in atTop, Sizes (large n) c (3*n) (low c n) (high c n) := by
  filter_upwards [eventually_gt_atTop c] with n i
  unfold high low large
  exact ⟨p,by omega,by omega,rfl,by omega⟩

lemma usable_low (c : ℕ) : Usable (low c) := by
  filter_upwards [eventually_ge_atTop c] with n i
  unfold low large
  omega

lemma usable_high (c : ℕ) : Usable (high c) := by
  filter_upwards [eventually_ge_atTop c] with n i
  unfold high low large
  omega

lemma usable_large : Usable large :=
  .of_forall fun n => ⟨by unfold large;omega,le_rfl⟩

variable {b : ℕ → ℕ}

lemma Usable.escape (h : Usable b) : Tendsto b atTop atTop :=
  tendsto_atTop_mono' _ (h.mono fun n q => le_trans (show n ≤ 3*n by omega) q.1) tendsto_id

lemma Usable.comparable (h : Usable b) :
    Comparable atTop (fun n => periods (large n) (large n) (b n)) := by
  refine ⟨fun n => 2*(n:ℝ),4,by norm_num,tendsto_natCast_atTop_atTop.const_mul_atTop two_pos,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n y i
  obtain ⟨h₁,h₂⟩ := y
  unfold large at h₂
  have e : (1:ℝ) ≤ n := by exact_mod_cast i
  have f : 3*(n:ℝ) ≤ b n := by exact_mod_cast h₁
  have g : (b n:ℝ) ≤ 9*n+3 := by exact_mod_cast h₂
  intro j
  fin_cases j <;> simp [periods,large,BoxControl.length] <;> constructor <;> linarith

lemma Usable.clear (h : Usable b) (p : Function.Injective P.pos) :
    ∀ᶠ n in atTop, Clear P (periods (large n) (large n) (b n)) := by
  filter_upwards [h.escape.eventually (moved p).rooms,usable_large.escape.eventually (moved p).rooms]
    with n q o
  exact (shift_clear ..).mp (inside (moved p) o o q).clear

#print axioms sizes
#print axioms usable_low
#print axioms usable_high
#print axioms usable_large
#print axioms Usable.escape
#print axioms Usable.comparable
#print axioms Usable.clear

end YMCS.Marked.InfiniteBox.FourStrip
