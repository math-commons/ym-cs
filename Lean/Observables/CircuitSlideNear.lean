import CircuitNear

/-!
# The spatial plateau is independent of fixed preparatory time shifts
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


open Corner.Circuit (Setting InRange boxes coupling lengthens)
variable {L J T M U₀ U₁ : α → ℕ} {d : ℕ} {σ : ℝ} {o e : Axis}

open Periodic (regulator)
open Corner.Circuit (resize physicalAt)
variable {X₂ Y₂ T₂ : α → ℕ}

open Space (travel flat axis)
open Corner.Clover (negateAxis pair_separate)
open Corner.Circuit (Short Source turned Inputs)
open Cyclic
open Corner.Clover (mirrorPlan)
variable {H₀ : ℝ}
open Circuit (stepAt)
variable {P₂ : α → ℕ}

lemma steady_time (h : Model l r n F ψ R₀) (q : Fin n → ℝ) (x y : StateWord) (t : ℝ≥0) :
    h.limit q (advance x t) y = h.limit q x y := by
  have e (i : Fin n) : character h.S i (advance x t) = character h.S i x := by
    apply mul_right_cancel₀ (Choice.weight_ne h.S i)
    rw [← h.coord_inner,← h.coord_inner,← h.theory.shifts.2]
    exact (F.symm t _ _).symm.trans (by rw [(h.S.joint i).1 t])
  simp only [Selected.Model.limit,e]

lemma commute_travel (x : StateWord) (t : ℝ≥0) (u : Period) :
    advance (travel x u) t = travel (advance x t) u := by
  have e : move (InfiniteBox.shift x.data (Space.flat u)) t =
      InfiniteBox.shift (move x.data t) (Space.flat u) := by
    unfold move InfiniteBox.shift
    congr 1
    funext j k
    ring
  simp only [travel,advance,StateWord.mk.injEq]
  exact ⟨trivial,heq_of_eq e⟩

lemma steady_space (h : Model l r n F ψ R₀) (a : Probability q) (x y : StateWord) (t : ℝ≥0) :
    Tendsto (fun j : ℕ => reflection (mixture h.S q) (advance (travel x (axis 1 j)) t) y)
      atTop (𝓝 (h.limit q x y)) := by
  simp only [commute_travel]
  rw [← steady_time h q x y t]
  exact h.space_limit a (Space.escaping_axis (by decide : (1:Axis) ≠ 2)) (advance x t) y

#print axioms steady_time
#print axioms commute_travel
#print axioms steady_space

end YMCS.Marked.InfiniteBox.Frozen
