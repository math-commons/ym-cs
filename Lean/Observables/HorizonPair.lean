import HorizonStrong

/-!
# Two separated clusters of clovers with arbitrary relative displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

def joined (P : Plan m) (D : Plan n) (u : Period) : Plan (m+n) :=
  ⟨Fin.append P.labels D.labels,Fin.append (shift P u).pos D.pos⟩

def corr (l : ℕ) (P : Plan m) (D : Plan n) (u : Period) := plane l (joined P D u)

def reflect (P : Plan m) : Plan m := ⟨P.labels,negateTime ∘ P.pos⟩

lemma reflect_inj (h : Function.Injective P.pos) : Function.Injective (reflect P).pos :=
  negate_inj.comp h

lemma join_eq (P : Plan m) (D : Plan n) (u : Period) :
    joined P (reflect D) u = pair (shift P u) D := rfl

lemma travel_entry (h : Action φ U) (g : Theory l A φ) (x y : StateWord) (u : Period) :
    ⟪φ y,U u (φ x)⟫_ℂ = InfiniteBox.sign y.data * corr l x.data (reflect y.data) (flat u) := by
  rw [h.2,g.products.inner]
  rfl

lemma mirror_twice (v : Period) (j : Axis) : negateTime (negateTime v) j = v j := by
  simp only [negateTime]
  split <;> simp

lemma past_future (P : Plan m) (D : Plan n) (u : Period) (B : ℝ) :
    shift (joined P D u) (clock (-B)) =
      pair (move (shift (move P B) (flat u)) (u 2-2*B)) (reflect (move D (-B))) := by
  refine congrArg (Plan.mk _) (funext fun j => ?_)
  induction j using Fin.addCases
  · simp only [shift,joined,Fin.append_left,move]
    funext i
    simp only [flat,clock]
    split
    next e => rw [e];ring
    ring
  simp only [shift,joined,Fin.append_right,move,reflect,Function.comp_apply]
  funext i
  rw [mirror_twice]

lemma buffer (a : Function.Injective P.pos) (d : Function.Injective D.pos) :
    ∃ B : ℝ, 0 < B ∧ Upper (move P B) ∧ Upper (reflect (move D (-B))) := by
  obtain ⟨x,p⟩ := (Set.finite_range (fun i => -P.pos i 2)).bddAbove
  obtain ⟨y,q⟩ := (Set.finite_range (fun i => D.pos i 2)).bddAbove
  obtain ⟨B,i,j,k⟩ := ((eventually_gt_atTop 0).and
    ((eventually_gt_atTop x).and (eventually_gt_atTop y))).exists
  refine ⟨B,i,⟨fun _ _ e => a (add_right_cancel e),fun t => ?_⟩,
    reflect_inj (P:=move D (-B)) (fun _ _ e => d (add_right_cancel e)),fun t => ?_⟩
  · simp only [move,shift,clock,if_true]
    linarith only [show -P.pos t 2 ≤ x from p ⟨t,rfl⟩,j]
  simp only [reflect,move,shift,Function.comp_apply,negateTime,clock,if_true]
  linarith only [show D.pos t 2 ≤ y from q ⟨t,rfl⟩,k]

#print axioms reflect_inj
#print axioms join_eq
#print axioms travel_entry
#print axioms mirror_twice
#print axioms past_future
#print axioms buffer

end YMCS.Marked.InfiniteBox.Space
