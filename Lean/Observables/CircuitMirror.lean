import CircuitSource

/-!
# A reflected probe remains local in every direction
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

lemma back_local (v : ∀ e, With e r f₀) (o e : Axis) : With e r (back o r f₀) := by
  by_cases k : e=o
  · subst e
    exact (v o).back
  refine ⟨(v e).1.back o r,fun W A h => congrArg conj ((v e).2 _ _ ?_)⟩
  intro x i a b
  have y : Clover.endRow r r o x i e = x e := if_neg k
  have p := h (Clover.endRow r r o x i) i (by rwa [y]) (by rwa [y])
  simp only [endView,p]

def reversePlan (o : Axis) (H : ℝ) (a : Plan m) :=
  InfiniteBox.shift (mirrorPlan o a) (axis o (H/2))

lemma reverse_inside (v : Inside a (fun _ => H)) (o : Axis) :
    Inside (reversePlan o H a) (fun _ => H) := by
  refine ⟨v.1,fun _ _ t => (Clover.neg_injective o).comp v.2.1
    (funext fun j => add_right_cancel (congrFun t j)),fun j e => ?_⟩
  by_cases k : e=o
  · simp only [reversePlan,InfiniteBox.shift,mirrorPlan,Function.comp_apply,axis,
      negateAxis,if_pos k]
    constructor <;> linarith [(v.2.2 j e).1,(v.2.2 j e).2]
  simpa [reversePlan,InfiniteBox.shift,mirrorPlan,axis,negateAxis,k] using v.2.2 j e

def flipAt (o : Axis) (U : α → ℕ) (X₀ : α → Input → ℂ) (i : α) := back o (U i) (X₀ i)

lemma Probe.back (p : Probe φ G l U X₀ c a) (o : Axis)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (w : Tendsto (fun i => (G i).a*(U i:ℝ)) φ (𝓝 (H/2))) :
    Probe φ G l U (flipAt o U X₀) (conj c * signAt o a) (reversePlan o H a) := by
  obtain ⟨Z,t,u⟩ := p
  have z : Tendsto (fun i => (G i).a*((U i+1:ℕ):ℝ)) φ (𝓝 (H/2)) := by
    simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_zero] using w.add v
  refine ⟨_,track_axis (track_flip v t o) o z,?_⟩
  filter_upwards [u] with i a₀
  exact ⟨back_local a₀.1 o,a₀.2.flip (a₀.1 o).2⟩

#print axioms back_local
#print axioms reverse_inside
#print axioms Probe.back

end YMCS.Marked.InfiniteBox.Frozen
