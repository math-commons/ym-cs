import ElementaryCut

/-!
# Moving an isolated earliest slot through its singleton vector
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

lemma isolate (l : ℕ) (a : Function.Injective P₀.pos) (h : Isolated P₀.pos i₀ s₀) :
    plane l P₀ =
      plane l (pair (remaining P₀ i₀ s₀) (atom (P₀.labels i₀) (mirrorAt s₀ (P₀.pos i₀)))) := by
  let E := shift P₀ (clock (-s₀))
  have y : Function.Injective E.pos := fun _ _ e => a (add_right_cancel e)
  rw [plane_translate l a (clock (-s₀))]
  symm
  have v := pair_inj (remaining_upper a h) (atom_upper (P₀.labels i₀) (mirror_pos h.1))
  refine reorder l v y (swapEnd i₀) ?_ ?_
  · intro j
    induction j using Fin.addCases
    · simp only [pair,Fin.append_left]; rfl
    simp only [pair,Fin.append_right,swap_last]; rfl
  intro j
  induction j using Fin.addCases
  · simp only [pair,Fin.append_left]; rfl
  simp only [pair,Fin.append_right,swap_last]
  funext k
  simp only [Function.comp_apply,atom,mirrorAt,negateTime,shift,Pi.add_apply]
  split <;> simp

def Slide (l : ℕ) (k : Axis) (Q : Period → Period → Prop) :=
  ∀ {m} (p : Fin m → Label) {V W : Locations m} {i : Fin m},
    Function.Injective V → Function.Injective W → Others V W i →
    First V i k → First W i k → Q (V i) (W i) →
    plane l ⟨p,V⟩ = plane l ⟨p,W⟩

theorem slide_of_equal (g : Theory l A φ)
    (d : ∀ (p : Label) (u v : Period) (s : ℝ) (a : u 2 < s) (b : v 2 < s), Q u v →
      φ (point p (mirrorAt s u) (mirror_pos a)) = φ (point p (mirrorAt s v) (mirror_pos b))) :
    Slide l 2 Q := by
  intro m p V W i x y e a b q
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨s,r,t⟩ := middle a b e
    have z : remaining ⟨p,W⟩ i s = remaining ⟨p,V⟩ i s := by
      refine congrArg (Plan.mk _) (funext fun j => ?_)
      simp only [e _ (prior_ne i j)]
    let X : StateWord := ⟨n,remaining ⟨p,V⟩ i s,remaining_upper (P₀:=⟨p,V⟩) x r⟩
    rw [isolate (P₀:=⟨p,V⟩) l x r,isolate (P₀:=⟨p,W⟩) l y t,z]
    exact pair_same g X (p i) _ _ (d _ _ _ s r.1 t.1 q)

theorem Quiet.time (h : Quiet l) (g : Theory l A φ) : Slide l 2 Parallel := by
  refine slide_of_equal g fun p u v s a b q => h.parallel g p _ _ ?_
  intro k r
  simp only [mirrorAt,negateTime,r,if_false,Pi.add_apply,q k r]

#print axioms isolate
#print axioms slide_of_equal
#print axioms Quiet.time

end YMCS.Marked.InfiniteBox.Elementary
