import BoxExhaustion

/-!
# Joining two positive-time words across a reflection plane
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

def Upper (P : Plan m) := Function.Injective P.pos ∧ ∀ j, 0 < P.pos j 2

def negateTime (v : Period) (i : Axis) : ℝ := if i=2 then -v i else v i

def pair (P : Plan m) (D : Plan n) : Plan (m+n) :=
  ⟨Fin.append P.labels D.labels,Fin.append P.pos (negateTime ∘ D.pos)⟩

lemma negate_inj : Function.Injective negateTime := by
  intro x y e
  funext i
  have h := congrFun e i
  by_cases p : i = 2 <;> simpa [negateTime,p] using h

lemma pair_inj (p : Upper P) (q : Upper D) : Function.Injective (pair P D).pos := by
  have x (j k) : P.pos j ≠ negateTime (D.pos k) := by
    intro e
    have u := congrFun e 2
    simp only [negateTime,if_true] at u
    linarith [p.2 j,q.2 k]
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [pair,Fin.append_left,Fin.append_right,Function.comp_apply]
  · exact fun e => congrArg _ (p.1 e)
  · exact fun e => (x _ _ e).elim
  · exact fun e => (x _ _ e.symm).elim
  exact fun e => congrArg _ (q.1 (negate_inj e))

def flippedIndex (x : Axis → ℤ) (i : Axis) := if i = 2 then -x i - 1 else x i

def doubled (X : Coordinates m) (Y : Coordinates n) : Coordinates (m+n) :=
  fun w => Fin.append (X w) (flippedIndex ∘ Y w)

lemma tracks_pair (p : Tracks P X) (q : Tracks D Y) : Tracks (pair P D) (doubled X Y) := by
  intro j i
  induction j using Fin.addCases with
  | left j => simpa only [pair,doubled,Fin.append_left] using p j i
  | right j =>
    simp only [pair,doubled,Fin.append_right,Function.comp_apply,negateTime,flippedIndex]
    by_cases h : i = 2
    · have a := (q j i).neg.sub BoxControl.shrinks
      rw [sub_zero] at a
      simp only [h,if_true,Int.cast_sub,Int.cast_neg,Int.cast_one,mul_sub,mul_neg,mul_one]
      subst i
      exact a
    simp only [h,if_false]
    exact q j i

def lattice (N : Shape) (X : Coordinates m) (w : Mesh 1) (j : Fin m) : Site N :=
  fun i => (X w j i : ℤ)

lemma mirror_lattice (N : Shape) (X : Coordinates m) (Y : Coordinates n) (w : Mesh 1)
    (j : Fin n) :
    lattice N (doubled X Y) w (Fin.natAdd m j) = reflectSite (lattice N Y w j) := by
  funext i
  by_cases h : i = 2 <;> simp [lattice,doubled,flippedIndex,reflectSite,rev,mirror,h]

#print axioms negate_inj
#print axioms pair_inj
#print axioms tracks_pair
#print axioms mirror_lattice

end YMCS.Marked.InfiniteBox
