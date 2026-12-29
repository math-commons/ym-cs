import FourStripPlane
import EnergyUnbounded

/-!
# Equality up to a finite relabelling of clover insertions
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

variable {P' : Plan a} {D' : Plan b} {Q : Plan c}

def Rel (P : Plan m) (D : Plan n) :=
  ∃ f : Fin m ≃ Fin n, (∀ i, P.labels i = D.labels (f i)) ∧ ∀ i, P.pos i = D.pos (f i)

lemma Rel.refl (P : Plan m) : Rel P P := ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl⟩

lemma Rel.symm (h : Rel P D) : Rel D P := by
  obtain ⟨f,p,q⟩ := h
  exact ⟨f.symm,fun i => by rw [p,f.apply_symm_apply],fun i => by rw [q,f.apply_symm_apply]⟩

lemma Rel.trans (h : Rel P D) (k : Rel D Q) : Rel P Q := by
  obtain ⟨f,p,q⟩ := h
  obtain ⟨g,a,b⟩ := k
  exact ⟨f.trans g,fun i => (p i).trans (a _),fun i => (q i).trans (b _)⟩

lemma Rel.valid (h : Rel P D) (x : Function.Injective P.pos) : Function.Injective D.pos := by
  obtain ⟨f,_,q⟩ := h
  intro i j
  obtain ⟨a,rfl⟩ := f.surjective i
  obtain ⟨b,rfl⟩ := f.surjective j
  rw [← q,← q]
  exact fun e => congrArg f (x e)

lemma Rel.view (h : Rel P D) (x : Function.Injective P.pos) (l : ℕ) : plane l P = plane l D := by
  have y := h.valid x
  obtain ⟨f,p,q⟩ := h
  exact Elementary.reorder l x y f p q

lemma Rel.slide (h : Rel P D) (u : Period) : Rel (shift P u) (shift D u) := by
  obtain ⟨f,p,q⟩ := h
  exact ⟨f,p,fun i => by simp only [shift,q]⟩

lemma Rel.mirror (h : Rel P D) : Rel (Space.reflect P) (Space.reflect D) := by
  obtain ⟨f,p,q⟩ := h
  exact ⟨f,p,fun i => congrArg negateTime (q i)⟩

lemma Rel.add (h : Rel P P') (k : Rel D D') : Rel (stack P D) (stack P' D') := by
  obtain ⟨f,p,q⟩ := h
  obtain ⟨g,o,y⟩ := k
  refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr f g).trans finSumFinEquiv),?_,?_⟩
  all_goals
    intro i
    induction i using Fin.addCases <;> simp [stack,p,q,o,y]

lemma flip (P : Plan m) (D : Plan n) : Rel (stack P D) (stack D P) := by
  refine ⟨finAddFlip,?_,?_⟩
  all_goals
    intro i
    induction i using Fin.addCases <;>
      simp [stack,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd]

#print axioms Rel.refl
#print axioms Rel.symm
#print axioms Rel.trans
#print axioms Rel.valid
#print axioms Rel.view
#print axioms Rel.slide
#print axioms Rel.mirror
#print axioms Rel.add
#print axioms flip

end YMCS.Marked.InfiniteBox.FourStrip
