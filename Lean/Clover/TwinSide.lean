import TwinSegment
/-!
# Every aligned segment in the closed half has the correct pasted field
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Axes
open YMCS.TreeQuotient (segment)
open Prediction YMCS.LatticePaths
variable {x : Site N} {i : Axis}

lemma parallel (c : Cut N) (h : i ≠ c.axis) (B U V : Field N)
    (inside : c.inside false x) (n : ℕ) :
    run (c.paste B U V) i x n =
      if c.wall false x then run B i x n else run U i x n := by
  induction n generalizing x with
  | zero =>
    split <;> rfl
  | succ n ih =>
    have e : c.height (Torus.step x i) = c.height x := c.height_side _ h
    have a : c.inside false (Torus.step x i) := by rwa [Cut.inside,e]
    have w : c.wall false (Torus.step x i) ↔ c.wall false x := by rw [Cut.wall,e,Cut.wall]
    rw [pop,ih a,if_congr w rfl rfl]
    have z : c.long i = false := decide_eq_false h
    rw [Cut.paste,z,if_pos inside]
    split <;> rw [pop]

lemma normal (c : Cut N) (B U V : Field N) (n : ℕ) (a : c.height x + n ≤ c.width) :
    run (c.paste B U V) c.axis x n = run U c.axis x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e : c.inside true x := by simp [Cut.inside]; omega
    have z : c.long c.axis = true := by simp [Cut.long]
    have b : ¬ c.wall true x := by simp [Cut.wall]
    rw [pop,pop,Cut.paste,z,if_neg b,if_pos e,ih]
    rw [c.height_up e]
    omega

lemma near (l : ℕ+) (c : Cut N) (B U V : Field (Cells.fine l N))
    (e : Place N) (he : c.inside (c.long e.2) e.1) :
    Forest.straight l N ((lifted l c).paste B U V) e =
      c.paste (Forest.straight l N B) (Forest.straight l N U) (Forest.straight l N V) e := by
  obtain ⟨x,i⟩ := e
  change c.inside (c.long i) x at he
  rw [Cut.paste, if_pos he]
  by_cases a : i = c.axis
  · subst i
    simp only [Cut.long,decide_true,Cut.inside,Bool.toNat_true] at he
    have z : ¬ c.wall (c.long c.axis) x := by simp [Cut.wall,Cut.long]
    rw [if_neg z]
    apply normal (lifted l c)
    rw [distance,width]
    simpa only [mul_add,mul_one] using Nat.mul_le_mul_left l.val he
  have h : c.long i = false := decide_eq_false a
  rw [h] at he ⊢
  have p : (lifted l c).inside false (Cells.start l x) := by
    simp only [Cut.inside,Bool.toNat_false,add_zero,distance,width] at he ⊢
    exact Nat.mul_le_mul_left _ he
  have w : (lifted l c).wall false (Cells.start l x) ↔ c.wall false x := by
    simp only [Cut.wall,distance,width,Nat.mul_eq_zero,l.ne_zero,false_or,
      mul_right_inj' l.ne_zero]
  change run _ i (Cells.start l x) l.val = _
  rw [parallel (lifted l c) a B U V p,if_congr w rfl rfl]
  rfl

#print axioms near

end Axes

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
