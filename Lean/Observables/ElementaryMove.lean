import ElementaryFreedom

/-!
# Moving the earliest point past every other point through an exposed side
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

lemma Others.via (a : Others V W i) (b : Others V U i) : Others W U i :=
  fun j h => (a j h).symm.trans (b j h)

lemma other_update (V : Locations m) (i : Fin m) (u : Period) : Others V (update V i u) i :=
  fun _ e => (Function.update_of_ne e _ _).symm

lemma First.injective (h : First W i k) (a : Function.Injective V) (e : Others V W i) :
    Function.Injective W := by
  intro x y d
  by_cases b : x = i
  · subst x
    exact by_contra fun f => (h y (Ne.symm f)).ne (congrFun d k)
  by_cases c : y = i
  · subst y
    exact ((h x b).ne (congrFun d.symm k)).elim
  exact a ((e x b).trans (d.trans (e y c).symm))

lemma update_first (a : ∀ j, j ≠ i → u k < V j k) :
    First (update V i u) i k := by
  intro j e
  rw [Function.update_self,Function.update_of_ne e]
  exact a j e

structure Outside (V : Locations m) (u : Period) : Prop where
  left : ∀ j, u 0 < V j 0
  late : ∀ j, V j 2 < u 2

lemma outside_pair (V W : Locations m) : ∃ u, Outside V u ∧ Outside W u := by
  have h : ∀ᶠ t : ℝ in atTop, ∀ j,
      -V j 0 < t ∧ -W j 0 < t ∧ V j 2 < t ∧ W j 2 < t :=
    eventually_all.mpr fun _ => (eventually_gt_atTop _).and ((eventually_gt_atTop _).and
      ((eventually_gt_atTop _).and (eventually_gt_atTop _)))
  obtain ⟨t,p⟩ := h.exists
  exact ⟨![-t,0,t],⟨fun j => (by change -t < V j 0;linarith [(p j).1]),fun j => (p j).2.2.1⟩,
    fun j => (by change -t < W j 0;linarith [(p j).2.1]),fun j => (p j).2.2.2⟩

theorem sweep (a : Free l 2) (b : Free l 0) (p : Fin m → Label)
    (x : Function.Injective V) (e : First V i 2) (h : Outside V u) :
    plane l ⟨p,V⟩ = plane l ⟨p,update V i u⟩ := by
  let z : Period := ![u 0,0,V i 2]
  have e₁ : First (update V i z) i 2 := update_first (fun j q => e j q)
  have e₂ : First (update V i z) i 0 := update_first (fun j _ => h.left j)
  have e₃ : First (update V i u) i 0 := update_first (fun j _ => h.left j)
  have g := other_update V i z
  have t := other_update V i u
  have v := e₁.injective x g
  exact (a p x v g e e₁ trivial).trans (b p v (e₃.injective x t) (g.via t) e₂ e₃ trivial)

#print axioms Others.via
#print axioms other_update
#print axioms First.injective
#print axioms update_first
#print axioms outside_pair
#print axioms sweep

end YMCS.Marked.InfiniteBox.Elementary
