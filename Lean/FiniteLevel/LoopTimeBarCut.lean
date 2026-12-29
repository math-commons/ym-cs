import LoopTimeBarPath
/-!
# Locality of open staples and a transverse signed contraction
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bar
variable {i j k : Axis} {c : Cut N} {m n l : ℕ} {β : ℝ}

variable (c : Cut N)

lemma height_next (x : Site N) (h : c.height x < c.width) :
    c.height (Torus.step x c.axis) = c.height x + 1 := by
  have z : c.coord (Torus.step x c.axis) = (↑(c.height x + 1) : ZMod (N c.axis).val) := by
    rw [Nat.cast_add,Nat.cast_one,Cut.height,ZMod.natCast_zmod_val]
    simp [Cut.coord,Torus.step]
    abel
  rw [Cut.height,z,ZMod.val_natCast_of_lt]
  rw [c.period_width]
  omega

lemma staple_near (h : j ≠ c.axis) (B U V : Field N) (x : Site N) (n : ℕ)
    (z : c.height x + n ≤ c.width) :
    staple c.axis j (c.paste B U V) x n = staple c.axis j (c.paste B U U) x n := by
  induction n generalizing x with
  | zero =>
    exact c.paste_near B U V U (x,j) (by simp [Cut.inside,Cut.long,h];omega)
  | succ n ih =>
    have q : c.height (Torus.step x j) = c.height x := by
      simp [Cut.height,Cut.coord,Torus.step,Ne.symm h]
    rw [staple,staple,ih _ (by rw [height_next _ _ (by omega)];omega)]
    rw [c.paste_near B U V U (x,c.axis) (by simp [Cut.inside,Cut.long];omega),
      c.paste_near B U V U (Torus.step x j,c.axis) (by simp [Cut.inside,Cut.long,q];omega)]

lemma trans (a : i ≠ k) (b : j ≠ k) (U V : Field N) (x : Site N)
    (q : ∀ (y : Site N) (s : Axis), y k = x k → s ≠ k → U (y,s) = V (y,s)) (n : ℕ) :
    staple i j U x n = staple i j V x n := by
  induction n generalizing x with
  | zero => exact q x j rfl b
  | succ n ih =>
    have d (x : Site N) (t : Axis) (w : t ≠ k) : Torus.step x t k = x k :=
      by simp [Torus.step,Ne.symm w]
    rw [staple,staple,q x i rfl a,q _ _ (d x j b) a,
      ih _ (fun y s r => q y s (r.trans (d x i a)))]

lemma short (d : EvenBox N) (β : ℝ) (l : ℕ) (i j : Axis) (n : ℕ) :
    |row β l i j N n| ≤ 1 := by
  obtain ⟨k,a,b⟩ := (by decide : ∀ i j : Axis, ∃ k, i ≠ k ∧ j ≠ k) i j
  let F : Layer N k := ⟨0,closed i j 0 n,closed_cont _ _ _ _,fun _ => bound _,
    fun U V h => by rw [closed,closed,trans a b U V _ h,h 0 j rfl b]⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  have w : Layer.eval [F] = closed i j 0 n := funext fun U => by
    rw [Layer.cons,Layer.nil,mul_one]
  rw [← w]
  exact Layer.expectation_bound d β (l:ℤ) [F]

end Bar

#print axioms Bar.height_next
#print axioms Bar.staple_near
#print axioms Bar.trans
#print axioms Bar.short

end YMCS.Torus.WilsonLoop.Time
