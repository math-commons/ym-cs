import CircuitProbe

/-!
# Clustering with moving probes at a fixed transverse offset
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
open Corner.Circuit (Short spin Source turned Inputs)

lemma track_axis (u : Clover.Tracks φ G a Z₀) (o : Axis)
    (y : Tendsto (fun i => (G i).a * (S₀ i:ℝ)) φ (𝓝 H)) :
    Clover.Tracks φ G (InfiniteBox.shift a (axis o H))
      (fun i => translateTicks o (Z₀ i) (S₀ i)) := by
  intro j d
  by_cases k : d=o
  · subst d
    simpa only [InfiniteBox.shift,axis,translateTicks,if_true,Int.cast_add,Int.cast_natCast,
      mul_add] using (u j o).add y
  simpa [InfiniteBox.shift,axis,translateTicks,k] using u j d

lemma track_flip (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : Clover.Tracks φ G a Z₀) (o : Axis) :
    Clover.Tracks φ G ⟨a.labels,negateAxis o ∘ a.pos⟩ (fun i => reverseTick o ∘ Z₀ i) := by
  intro j d
  simp only [Function.comp_apply,negateAxis,reverseTick]
  by_cases p : d=o
  · have z := (u j d).neg.sub v
    rw [sub_zero] at z
    simp only [p,if_true,Int.cast_sub,Int.cast_neg,Int.cast_one,mul_sub,mul_neg,mul_one]
    subst d
    exact z
  simp only [p,if_false]
  exact u j d

lemma track_duo (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : Clover.Tracks φ G a Z₀) (o : Axis) :
    Clover.Tracks φ G (pairPlan o a a)
      (fun i => Fin.append (translateTicks o (Z₀ i) 0) (reverseTick o ∘ Z₀ i)) := by
  intro j d
  cases j using Fin.addCases with
  | left j => simpa [pairPlan,translateTicks] using u j d
  | right j => simpa only [pairPlan,Fin.append_right] using track_flip v u o j d

#print axioms track_axis
#print axioms track_flip
#print axioms track_duo

end YMCS.Marked.InfiniteBox.Frozen
