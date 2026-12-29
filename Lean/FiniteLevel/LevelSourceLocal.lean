import LevelStationFree
import LevelSchwarzSecond
/-!
# Local analytic entries before any choice of complex center
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
abbrev Vec (ι : Type) := ι → Cut.Space

structure Input (ι α : Type) [Fintype ι] (r : ℝ) where
  S : α → Finset ι
  some : ∀ a, (S a).Nonempty
  B : α → ℝ
  f : α → Vec ι → ℂ
  ctrl : ∀ a, Control (f a) r (B a)
  dep : ∀ a X Y, (∀ i ∈ S a, X i = Y i) → f a X = f a Y

def mask (S : Finset ι) : Vec ι →L[ℂ] Vec ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y i => if i ∈ S then y i else 0
      map_add' := by
        intro x y
        funext i
        by_cases h : i ∈ S <;> simp [h]
      map_smul' := by
        intro c x
        funext i
        by_cases h : i ∈ S <;> simp [h] }

lemma support (S : Finset ι) (y : Vec ι) (i : ι) :
    mask S y i = if i ∈ S then y i else 0 := by
  by_cases h : i ∈ S
  · simp [h,mask]
  · simp [h,mask]

lemma bounded {S : Finset ι} {Y : Vec ι} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i ∈ S, ‖Y i‖ ≤ d) : ‖mask S Y‖ ≤ d := by
  rw [pi_norm_le_iff_of_nonneg hd]
  intro i
  rw [support]
  split
  · exact h _ ‹_›
  · simpa using hd

#print axioms support
#print axioms bounded

end Source

end YMCS.Level.PureGuard
