import FrozenList

/-!
# The signed pair can itself be probed as a single local word
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Frozen
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}


open Corner
open Corner.Clover (pairPlan reverseTick endView mirrorField signAt)
open Corner.Freeze (With Supported push face back law remoteValue)
open Five.Exterior.Counts (Thermodynamic)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Torus.Bridge.Chart (dim Input input)
open Multiples (cardPair)
open Choice (reflection)
variable {w : Mesh 1} {μ : ℝ} {k j t : ℕ} {c b : ℂ} {N : Shape}
variable {Z : Fin m → Axis → ℤ} {Z₀ : α → Fin m → Axis → ℤ}
variable {a' : Plan n} {Z' : Fin n → Axis → ℤ}
variable {f₀ g₀ : Input → ℂ}

open Half XJ XJ.Match XJ.Match.Cross.Gram.Board
variable {x₀ y₀ : StateWord}

variable {Z₂ : α → Fin n → Axis → ℤ} {S₀ : α → ℕ} {H : ℝ} {τ : ℝ≥0}
variable {X₀ X₁ : α → Input → ℂ} {U : α → ℕ}
open Periodic (firstVolume frozenValue)

open Corner.Clover (listBatch Batch)
variable {i₀ : Fin m} {B : Batch (Fin m)} {X : B.Sites}

lemma lifts (x : StateWord) (e : Inside y₀.data (fun _ => H)) :
    Upper (move (pairPlan 2 x.data y₀.data) (H/2)) := by
  have z := pair_inj x.upper y₀.upper
  refine ⟨fun _ _ t => z (add_right_cancel t),fun j => ?_⟩
  induction j using Fin.addCases with
  | left j =>
    simp only [move,InfiniteBox.shift,pairPlan,Fin.append_left,clock,if_true]
    exact add_pos (x.upper.2 j) (half_pos (e.1 2))
  | right j =>
    simp only [move,InfiniteBox.shift,pairPlan,Fin.append_right,Function.comp_apply,clock,
      Clover.negateAxis,if_true]
    linarith only [(e.2.2 j 2).2]

def together (x : StateWord) (e : Inside y₀.data (fun _ => H)) : StateWord :=
  ⟨_,_,lifts x e⟩

theorem together_value (h : Model l r n F ψ R₀) (i : Fin n) (x : StateWord)
    (e : Inside y₀.data (fun _ => H)) :
    InfiniteBox.sign y₀.data * character h.S i (together x e) =
      reflection (character h.S i) x y₀ := by
  rw [← h.point_law i,Choice.reflection]
  let u := clock (((Multiples.room y₀).choose:ℝ)/3)
  have w : (cardPair x y₀).data = InfiniteBox.shift (pairPlan 2 x.data y₀.data) u := by
    simp only [cardPair,FourStrip.panel,NNReal.coe_zero,move_zero]
    rfl
  have p := (cardPair x y₀).upper
  rw [w] at p
  have a : (⟨_,InfiniteBox.shift (pairPlan 2 x.data y₀.data) u,p⟩ : StateWord) =
      cardPair x y₀ := by simp only [← w];rfl
  rw [← a]
  exact congrArg (_ * ·) (h.translate _ (pairPlan 2 x.data y₀.data) (clock (H/2)) u (lifts x e) p)

theorem Aligned.cross (p : Aligned φ G l U X₀ x₀ 1) (p' : Aligned φ G l U X₁ y₀ 1)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (e : Inside y₀.data (fun _ => H))
    (w : Tendsto (fun i => (G i).a*(U i:ℝ)) φ (𝓝 (H/2))) :
    Aligned φ G l (fun i => U i+1+U i)
      (fun i => Freeze.face 2 (U i) 0 (X₀ i) (X₁ i)) (together x₀ e) (InfiniteBox.sign y₀.data) := by
  obtain ⟨Z,a,t⟩ := p
  obtain ⟨Z',b,t'⟩ := p'
  have u := combine_tracks v a b (H:=0) (S₀:=fun _ => 0) (by simp;exact tendsto_const_nhds)
  rw [move_zero] at u
  have z : Tendsto (fun i => (G i).a*((U i+1:ℕ):ℝ)) φ (𝓝 (H/2)) := by
    simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_zero] using w.add v
  refine ⟨_,lift_tracks u z,?_⟩
  filter_upwards [t,t'] with i h g
  refine ⟨FrozenRank.face_with h.1 g.1,?_⟩
  have k := h.2.faces g.2 g.1.2 0
  rw [map_one,one_mul,one_mul] at k
  exact k

#print axioms lifts
#print axioms together_value
#print axioms Aligned.cross

end YMCS.Marked.InfiniteBox.Frozen
