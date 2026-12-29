import FrozenTransfer

/-!
# At late common time each pure sector leaves a single rank one matrix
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

open Quantize (Fits Pairs Table rate)
open CrossTrace (Grid)
variable {M : Fin n → Grid m} {k₀ : ℕ}

open Space (travel vacuumPart)
open Selected (point point_prob)
open Choice (valueIn)

lemma reposition (R : Fin m → StateWord) :
    ∃ u, ∀ t : ℝ≥0, Octant (fun i => advance (travel (R i) u) t) := by
  obtain ⟨u,z,g⟩ := (Clover.list_future R (fun _ => 1)).locate
  have e : Space.flat u = u := by
    funext d
    by_cases h₀ : d = 2 <;> simp [Space.flat,h₀,z]
  refine ⟨u,fun t => ⟨fun j => (advance (travel (R j) u) t).upper.1,?_⟩⟩
  intro d i j
  change 0 < ((R i).data.pos j d + Space.flat u d) + clock t d
  rw [e]
  apply add_pos_of_pos_of_nonneg (g.2 d i j)
  unfold clock
  split <;> positivity

lemma travel_blank (u : Period) : travel empty u = empty := by
  simp only [travel,empty,InfiniteBox.shift,StateWord.mk.injEq,heq_eq_eq,true_and]
  congr 1
  exact funext fun j => Fin.elim0 j

lemma point_limit (h : Model l r n F ψ R₀) (i : Fin n) (x y : StateWord) :
    h.limit (point i) x y = conj (character h.S i y) * character h.S i x := by
  simp [Selected.Model.limit,Selected.point,apply_ite,ite_mul]

lemma pure_time (h : Model l r n F ψ R₀) (i : Fin n) (x y : StateWord) :
    Tendsto (fun j : ℕ => reflection (character h.S i) (advance x j) (advance y j)) atTop
      (𝓝 (conj (character h.S i y) * character h.S i x)) := by
  have a : Tendsto (fun j : ℕ => j+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j j) tendsto_id
  rw [← point_limit h,← h.point_law i]
  refine ((horizontal h (point_prob i) x y).comp a).congr fun j => ?_
  rw [Function.comp_apply,Nat.cast_add,← h.inner (point_prob i),← h.inner (point_prob i),
    ← (h.acts _).2,← (h.acts _).2,← (h.acts _).2,(h.flow _).symm,← (h.flow _).law]

#print axioms reposition
#print axioms travel_blank
#print axioms point_limit
#print axioms pure_time

end YMCS.Marked.InfiniteBox.Frozen
