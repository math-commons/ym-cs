import CloverRotation

/-! Signed oriented edge description of the four transported leaves. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Matrix WilsonFree
open scoped ComplexConjugate
namespace Half
variable (k₀ : Axis)

def moveTo (x : Site N) (i : Axis) (s : Bool) : Site N :=
  if s then x-Pi.single i 1 else step x i

def link (U : Field N) (x : Site N) (i : Axis) (s : Bool) : SU :=
  if s then (U (x-Pi.single i 1,i))⁻¹ else U (x,i)

def loopAt (U : Field N) (x : Site N) (i j : Axis) (s t : Bool) : SU :=
  link U x i s * link U (moveTo x i s) j t *
    (link U (moveTo x j t) i s)⁻¹ * (link U x j t)⁻¹

def orient (s t : Bool) (g : SU) := if s=t then g else g⁻¹

lemma oriented (U : Field N) (x : Site N) (i j : Axis) (s t : Bool) :
    leaf U x i j s t = orient s t (loopAt U x i j s t) := by
  let a : Site N := Pi.single i 1
  let b : Site N := Pi.single j 1
  have h₁ : x-a+b = x+b-a := by abel
  have h₂ : x-b+a = x+a-b := by abel
  have h₄ : x-b-a = x-a-b := by abel
  cases s <;> cases t <;>
    simp [leaf,orient,loopAt,path,face,moveTo,link,back,step,show (Pi.single i 1 : Site N) = a from rfl,
      show (Pi.single j 1 : Site N) = b from rfl,h₁,h₂,h₄] <;>
    group

def flip (i : Axis) (s : Bool) : Bool := if i=k₀ then s else !s

lemma move_mirror (x : Site N) (i : Axis) (s : Bool) :
    mirror k₀ (moveTo x i s) = moveTo (mirror k₀ x) i (flip k₀ i s) := by
  have e : step (x-Pi.single i 1) i = x := sub_add_cancel _ _
  by_cases h : i=k₀
  · subst i
    rw [flip,if_pos rfl]
    cases s
    · exact step_along k₀ x
    have q := step_along k₀ (x-Pi.single k₀ 1)
    rw [e] at q
    exact (eq_sub_iff_add_eq.mpr q.symm : _ = mirror k₀ x - Pi.single k₀ 1)
  cases s
  · simpa [flip,moveTo,h] using step_across k₀ h x
  have q := step_across k₀ h (x-Pi.single i 1)
  rw [e] at q
  simp only [flip,h,if_false,Bool.not_true,moveTo,if_true,Bool.false_eq_true,step]
  exact (sub_eq_iff_eq_add.mp q.symm)

lemma link_mirror (U : Field N) (x : Site N) (i : Axis) (s : Bool) :
    link (rotateLinks k₀ U) x i s = link U (mirror k₀ x) i (flip k₀ i s) := by
  by_cases h : i=k₀
  · subst i
    have b := move_mirror k₀ x k₀ true
    simp only [moveTo,flip,if_true] at b
    cases s <;> simp [link,rotateLinks,rolled,maybeInv,root_stays,flip,b]
  have b : root k₀ (x-Pi.single i 1) i = mirror k₀ x := by
    rw [root_across k₀ h,step,sub_add_cancel]
  cases s
  · simp [link,rotateLinks,rolled,maybeInv,flip,h,root_across k₀ h,step_across k₀ h]
  simp [link,rotateLinks,rolled,maybeInv,flip,h,b]

lemma loop_mirror (U : Field N) (x : Site N) (i j : Axis) (s t : Bool) :
    loopAt (rotateLinks k₀ U) x i j s t =
      loopAt U (mirror k₀ x) i j (flip k₀ i s) (flip k₀ j t) := by
  simp only [loopAt,link_mirror,move_mirror]

end Half

end YMCS.Marked
end
