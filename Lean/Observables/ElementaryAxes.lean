import ElementarySlide

/-!
# Moving a single exposed coordinate on any axis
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

def Along (k : Axis) (u v : Period) := ∀ j, j ≠ k → u j = v j

def Free (l : ℕ) (k : Axis) := Slide l k (fun _ _ => True)

lemma Slide.turn (h : Slide l k Q) {R₀ : Period → Period → Prop}
    (u : ∀ x y, R₀ x y → Q (x ∘ cyc) (y ∘ cyc)) : Slide l (cyc k) R₀ := by
  intro m p V W i a b e v w q
  have r : Function.Injective (spin ⟨p,V⟩).pos := spin_inj (P:=⟨p,V⟩) a
  have t : Function.Injective (spin ⟨p,W⟩).pos := spin_inj (P:=⟨p,W⟩) b
  rw [← rotate_plane (P:=⟨p,V⟩) l a,← rotate_plane (P:=⟨p,W⟩) l b]
  exact h _ r t (i:=i) (fun j d => funext fun o => congrFun (e j d) (cyc o)) v w (u _ _ q)

lemma turns (h : Slide l k (Along k)) : Slide l (cyc k) (Along (cyc k)) :=
  h.turn fun _ _ e _ w => e _ (fun v => w (cyc.injective v))

lemma Quiet.axes (h : Quiet l) (g : Theory l A φ) (k : Axis) : Slide l k (Along k) := by
  have a : Slide l 2 (Along 2) := h.time g
  intro m p
  fin_cases k
  · exact turns a p
  · exact turns (turns a) p
  exact a p

lemma Free.rotate (h : Free l k) : Free l (cyc k) :=
  fun p => Slide.turn (Q:=fun _ _ => True) (R₀:=fun _ _ => True) h (fun _ _ _ => trivial) p

def Distinct (V : Locations m) := Function.Injective (fun i => V i 2)

lemma Distinct.inj (h : Distinct V) : Function.Injective V :=
  fun _ _ e => h (congrFun e 2)

lemma Distinct.same (h : Distinct V) (w : ∀ i, W i 2 = V i 2) : Distinct W :=
  fun i j a => h ((w i).symm.trans (a.trans (w j)))

def place (V : Locations m) (k : Axis) (c : Fin m → ℝ) : Locations m :=
  fun i j => if j=k then c i else V i j

lemma Distinct.place (h : Distinct V) (u : k ≠ 2) (c : Fin m → ℝ) :
    Distinct (place V k c) :=
  h.same fun _ => if_neg (Ne.symm u)

#print axioms Slide.turn
#print axioms turns
#print axioms Quiet.axes
#print axioms Free.rotate
#print axioms Distinct.inj
#print axioms Distinct.same
#print axioms Distinct.place

end YMCS.Marked.InfiniteBox.Elementary
