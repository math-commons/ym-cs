import ElementaryFlow

/-!
# A common choice of position for the six singleton tests
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}

def atom (p : Label) (u : Period) : Plan 1 := ⟨fun _ => p,fun _ => u⟩

lemma atom_upper (p : Label) (g : 0 < u 2) : Upper (atom p u) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => g⟩

def point (p : Label) (u : Period) (g : 0 < u 2) : StateWord :=
  ⟨1,atom p u,atom_upper p g⟩

def onePoint (p : Label) := point p (clock 1) (by simp [clock])

lemma clock_two (s : ℝ) : clock s 2 = s := if_pos rfl

lemma above (g : 0 < u 2) (s : ℝ≥0) : 0 < (u+clock s) 2 := by
  rw [Pi.add_apply,clock_two]
  exact add_pos_of_pos_of_nonneg g s.2

lemma step_point (p : Label) (g : 0 < u 2) (s : ℝ≥0) :
    advance (point p u g) s = point p (u+clock s) (above g s) := rfl

lemma translate_pair (p : Label) (u v b₀ : Period) (e : b₀ 2 = 0) :
    shift (pair (atom p u) (atom p v)) b₀ = pair (atom p (u+b₀)) (atom p (v+b₀)) := by
  refine congrArg (Plan.mk _) ?_
  funext j k
  induction j using Fin.addCases
  · simp only [pair,atom,Fin.append_left,Pi.add_apply]
  simp only [pair,atom,Fin.append_right,Pi.add_apply,Function.comp_apply,negateTime]
  split
  · subst k
    rw [e,add_zero,add_zero]
  rfl

lemma transverse_kernel (l : ℕ) (p : Label) (a : 0 < u 2) (b : 0 < v 2)
    (c : 0 < (u+b₀) 2) (d : 0 < (v+b₀) 2) (e : b₀ 2 = 0) :
    kernel l (point p u a) (point p v b) =
      kernel l (point p (u+b₀) c) (point p (v+b₀) d) := by
  change InfiniteBox.sign (atom p v) * plane l (pair (atom p u) (atom p v)) =
    InfiniteBox.sign (atom p (v+b₀)) * plane l (pair (atom p (u+b₀)) (atom p (v+b₀)))
  rw [plane_translate l (pair_inj (atom_upper p a) (atom_upper p b)) b₀,translate_pair p u v b₀ e]
  rfl

lemma same_height (l : ℕ) (p : Label) (a : 0 < u 2) (b : 0 < v 2) (e : u 2 = v 2) (j : ℕ) :
    response l (point p u a) j = response l (point p v b) j := by
  let d := v-u
  have y : d 2 = 0 := sub_eq_zero.mpr e.symm
  have o : u+d = v := by unfold d; abel
  have w : u+clock (j : ℝ≥0)+d = v+clock (j : ℝ≥0) := by rw [add_right_comm,o]
  have c : 0 < (u+clock (j : ℝ≥0)+d) 2 := by rw [w]; exact above b j
  have f : 0 < (u+d) 2 := by rwa [o]
  have t := transverse_kernel l p (above a j) a c f y
  simp only [w,o] at t
  exact congrArg Complex.re t

#print axioms atom_upper
#print axioms clock_two
#print axioms above
#print axioms step_point
#print axioms translate_pair
#print axioms transverse_kernel
#print axioms same_height

end YMCS.Marked.InfiniteBox.Elementary
