import FourStripBoxes

/-!
# The price of a crossing tends to the thermal rank once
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

variable {b : ℕ → ℕ}

def weight (F : Period → ℝ) (z : ℝ) (n v : ℕ) :=
  LimitRank.Z (Stress.rect F) z (length v) (length (large n)) (length (large n))

lemma Usable.weight_limit (h : Usable b)
    (a : Fast (Stress.rect F₀) z d (pref d) μ) (v : 0 < μ) :
    Tendsto (fun n => weight F₀ z n (b n)) atTop (𝓝 (d:ℝ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes d v)
    (.of_forall fun _ => dist_nonneg) ?_
  have y : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  filter_upwards [y.eventually (a 4),h,eventually_ge_atTop 1] with n q i k
  obtain ⟨g,r⟩ := i
  unfold large at r
  have p : (1:ℝ) ≤ n := by exact_mod_cast k
  have f : 3*(n:ℝ) ≤ b n := by exact_mod_cast g
  have e : (b n:ℝ) ≤ 9*n+3 := by exact_mod_cast r
  have l : length (large n) ∈ Set.Icc (2*(n:ℝ)) (4*(2*(n:ℝ))) := by
    unfold BoxControl.length large
    push_cast
    constructor <;> linarith
  rw [Real.dist_eq]
  exact q _ (by unfold BoxControl.length;constructor <;> linarith) _ l _ l

theorem bill_limit (a : Fast (Stress.rect F₀) z d (pref d) μ) (p : 0 < d) (v : 0 < μ) (c : ℕ) :
    Tendsto (fun n => bill F₀ (large n) (large n) (high c n) (large n)) atTop (𝓝 (d:ℝ)) := by
  have g : (d:ℝ) ≠ 0 := by positivity
  have h := (((usable_high c).weight_limit a v).mul ((usable_low c).weight_limit a v)).div
    (usable_large.weight_limit a v) g
  rw [mul_div_cancel_right₀ _ g] at h
  refine h.congr' ?_
  filter_upwards [usable_low c] with n i
  rw [bill_ratio _ _ _ (by unfold high; omega : high c n ≤ large n) z]
  rw [show large n - high c n = low c n by unfold high;omega]
  rfl

#print axioms Usable.weight_limit
#print axioms bill_limit

end YMCS.Marked.InfiniteBox.FourStrip
