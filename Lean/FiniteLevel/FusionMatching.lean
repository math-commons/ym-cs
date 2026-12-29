import FusionShape
/-!
# Perfect matchings of two transverse field legs at each site
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
variable {I : Type} [Fintype I]
variable {l r n : ℕ} {c : Free.Span} {d u v : ℝ}

abbrev SitePair (I : Type) := Bool × I
abbrev Leg (I : Type) := Bool × I × Bool
def base (x : Leg I) : SitePair I := (x.1,x.2.1)
def flip (x : Leg I) : Leg I := (!x.1,x.2)

abbrev Matching (I : Type) :=
  {σ : Leg I → Leg I // Function.Involutive σ ∧ ∀ x, base (σ x) ≠ base x}

def direct (I : Type) : Matching I :=
  ⟨flip,by rintro ⟨b,j⟩; cases b <;> rfl,
    by rintro ⟨b,j⟩; cases b <;> simp [base,flip]⟩

omit [Fintype I] in
lemma no_fixed (σ : Matching I) (x : Leg I) : σ.val x ≠ x :=
  fun h => σ.property.2 x (congrArg base h)

def before (x y : Leg I) : Prop :=
  if x.1 = y.1 then Fintype.equivFin (I × Bool) x.2 < Fintype.equivFin (I × Bool) y.2
  else x.1 = false

lemma order_leg {x y : Leg I} (n : x ≠ y) : before x y ↔ ¬ before y x := by
  by_cases b : x.1 = y.1
  · have j : Fintype.equivFin (I × Bool) x.2 ≠ Fintype.equivFin (I × Bool) y.2 :=
      fun h => n (Prod.ext b ((Fintype.equivFin _).injective h))
    simp only [before,b,if_true,not_lt]
    exact lt_iff_le_not_ge.trans ⟨fun a => a.1,fun a => ⟨a,fun v => j (le_antisymm a v)⟩⟩
  simp only [before,if_neg b,if_neg (Ne.symm b)]
  cases h : x.1 <;> cases i : y.1 <;> simp_all

lemma before_direct (x : Leg I) : before x (flip x) ↔ x.1 = false := by
  cases h : x.1 <;> simp [before,flip,h]

#print axioms no_fixed
#print axioms order_leg
#print axioms before_direct

end YMCS.Marked.FiniteLevel.MixedUV
