import ElementarySqueeze

/-!
# When all singleton differences vanish the reflected kernel loses its spatial dependence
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

lemma squeeze_two (s : Scalar l r) (h : Slide l k (Along k)) (o : k ≠ 2)
    (p : Fin 2 → Label) {V : Locations 2} (b : Distinct V) :
    plane l ⟨p,V⟩ = plane l ⟨p,place V k (fun _ => 0)⟩ := by
  rcases lt_trichotomy (V 0 k) (V 1 k) with a|a|a
  · exact squeeze_first s h o p b (i:=0) (z₁:=V 1 k)
      (fun j e => by rw [show j=1 by omega];exact a)
      (fun j e => by rw [show j=1 by omega])
  · have e : place V k (fun _ => V 1 k) = V := by
      funext i j
      by_cases q : j=k
      · subst j
        simp only [place,if_true]
        fin_cases i
        · exact a.symm
        rfl
      exact if_neg q
    rw [← remove_offset l p b o (V 1 k),e]
  exact squeeze_first s h o p b (i:=1) (z₁:=V 0 k)
    (fun j e => by rw [show j=0 by omega];exact a)
    (fun j e => by rw [show j=0 by omega])

lemma Quiet.two (h : Quiet l) (g : Theory l A φ) (s : Scalar l r) (p : Fin 2 → Label)
    {V W : Locations 2} (b : Distinct V) (d : ∀ i, V i 2 = W i 2) :
    plane l ⟨p,V⟩ = plane l ⟨p,W⟩ := by
  have e := b.same (W:=W) fun i => (d i).symm
  have a (X : Locations 2) (u : Distinct X) :
      plane l ⟨p,X⟩ = plane l ⟨p,place (place X 0 (fun _ => 0)) 1 (fun _ => 0)⟩ :=
    (squeeze_two s (h.axes g 0) (by decide) p u).trans
      (squeeze_two s (h.axes g 1) (by decide) p (u.place (by decide : (0:Axis) ≠ 2) _))
  rw [a _ b,a _ e]
  congr 2
  funext i j
  fin_cases j <;> simp [place,d]

lemma two_distinct (p : Label) (a : 0 < u 2) (b : 0 < v 2) :
    Distinct (pair (atom p u) (atom p v)).pos := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · intro
    congr 1
    exact Subsingleton.elim _ _
  · simp only [pair,atom,Fin.append_left,Fin.append_right,Function.comp_apply,negateTime,if_true]
    intro e
    linarith
  · simp only [pair,atom,Fin.append_left,Fin.append_right,Function.comp_apply,negateTime,if_true]
    intro e
    linarith
  intro
  congr 1
  exact Subsingleton.elim _ _

lemma Quiet.kernel_point (h : Quiet l) (g : Theory l A φ) (s : Scalar l r) (p : Label)
    (a : 0 < u 2) (b : 0 < v 2) (c : 0 < b₀ 2) (d : 0 < d₀ 2)
    (e : u 2 = b₀ 2) (f : v 2 = d₀ 2) :
    kernel l (point p u a) (point p v b) = kernel l (point p b₀ c) (point p d₀ d) := by
  refine congrArg (InfiniteBox.sign (atom p v) * ·) (h.two g s _
    (W:=(pair (atom p b₀) (atom p d₀)).pos) (two_distinct p a b) ?_)
  intro i
  refine Fin.addCases (m:=1) (n:=1) (fun j => ?_) (fun j => ?_) i
  · simp only [pair,point,atom,Fin.append_left,e]
  simp only [pair,point,atom,Fin.append_right,Function.comp_apply,negateTime,if_true,f]

#print axioms squeeze_two
#print axioms Quiet.two
#print axioms two_distinct
#print axioms Quiet.kernel_point

end YMCS.Marked.InfiniteBox.Elementary
