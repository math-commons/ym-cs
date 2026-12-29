import ElementaryMove

/-!
# A finite induction matching the time order of two configurations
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
variable {Q : Period → Period → Prop} {i₀ : Fin (n+1)} {P₀ : Plan (n+1)}
variable {V₀ W₀ : Locations (n+1)} {s₀ : ℝ}
variable {U : Locations m} {B : Finset (Fin m)} {t : ℝ}
open Function (update)

def Follows (V W : Locations m) := ∀ i j, V i 2 < V j 2 → W i 2 < W j 2

lemma Follows.distinct (h : Follows V W) (g : Distinct V) : Distinct W := by
  intro i j e
  rcases lt_trichotomy (V i 2) (V j 2) with a|a|a
  · exact ((h i j a).ne e).elim
  · exact g a
  exact ((h j i a).ne e.symm).elim

lemma Follows.update_both (h : Follows V W) (x : Outside V u) (y : Outside W u) (i : Fin m) :
    Follows (update V i u) (update W i u) := by
  intro a b
  by_cases d : a=i
  · subst a
    rw [Function.update_self]
    by_cases e : b=i
    · subst b
      simp
    rw [Function.update_of_ne e]
    exact fun q => ((x.late b).not_gt q).elim
  rw [Function.update_of_ne d,Function.update_of_ne d]
  by_cases e : b=i
  · subst b
    rw [Function.update_self,Function.update_self]
    exact fun _ => y.late a
  rw [Function.update_of_ne e,Function.update_of_ne e]
  exact h a b

lemma Outside.distinct (h : Outside V u) (a : Distinct V) (i : Fin m) :
    Distinct (update V i u) := by
  intro j k
  change update V i u j 2 = update V i u k 2 → j = k
  by_cases d : j=i
  · subst j
    by_cases e : k=i
    · exact fun _ => e.symm
    rw [Function.update_self,Function.update_of_ne e]
    exact fun q => ((h.late k).ne q.symm).elim
  rw [Function.update_of_ne d]
  by_cases e : k=i
  · subst k
    rw [Function.update_self]
    exact fun q => ((h.late j).ne q).elim
  rw [Function.update_of_ne e]
  exact fun q => a q

def Aligned (B : Finset (Fin m)) (V W : Locations m) :=
  ∀ j, j ∉ B → V j = W j ∧ ∀ x ∈ B, V x 2 < V j 2

lemma Aligned.earliest (q : Aligned B V W) (d : Distinct V) (a : B.Nonempty) :
    ∃ i ∈ B, First V i 2 := by
  obtain ⟨i,g,w⟩ := B.exists_min_image (fun j => V j 2) a
  refine ⟨i,g,fun j e => ?_⟩
  by_cases y : j ∈ B
  · exact lt_of_le_of_ne (w j y) (fun r => e (d r.symm))
  exact (q j y).2 i g

lemma Aligned.step (q : Aligned B V W) (h : Outside V u) (i : Fin m) :
    Aligned (B.erase i) (update V i u) (update W i u) := by
  intro j g
  by_cases e : j=i
  · subst j
    rw [Function.update_self,Function.update_self]
    refine ⟨rfl,fun x y => ?_⟩
    rw [Function.update_of_ne (mem_erase.mp y).1]
    exact h.late _
  rw [Function.update_of_ne e,Function.update_of_ne e]
  have a := q _ (show j ∉ B from fun y => g (mem_erase.mpr ⟨e,y⟩))
  refine ⟨a.1,fun x y => ?_⟩
  rw [Function.update_of_ne (mem_erase.mp y).1]
  exact a.2 _ (mem_erase.mp y).2

#print axioms Follows.distinct
#print axioms Follows.update_both
#print axioms Outside.distinct
#print axioms Aligned.earliest
#print axioms Aligned.step

end YMCS.Marked.InfiniteBox.Elementary
