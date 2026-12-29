import CircuitMacroscopic

/-!
# The crossed insertion is another uniformly local probe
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
variable {p₀ n₀ : ℕ}

lemma crossed_local (v : ∀ d, With d r f₀) (w : ∀ d, With d r g₀) (o : Axis) :
    With o (r+1+r) (face 2 r 0 f₀ g₀) := by
  by_cases k : o=2
  · subst o
    exact FrozenRank.face_with (v 2) (w 2)
  refine ⟨(v o).1.face (w o).1 _ _ _,fun W A h => ?_⟩
  have x := ((v o).push (Ne.symm k) (r+0+1)).2.widen (by omega : r ≤ r+1+r)
  have y := (back_local w 2 o).2.widen (by omega : r ≤ r+1+r)
  exact congrArg₂ (· * ·) (x W A h) (y W A h)

lemma together_inside (v : Inside x₀.data (fun _ => H)) (w : Inside y₀.data (fun _ => H)) :
    Inside (together x₀ w).data (fun _ => 2*H) := by
  have h : 0 < H := v.1 2
  refine ⟨fun _ => mul_pos (by norm_num) h,(lifts x₀ w).1,?_⟩
  change ∀ j : Fin (x₀.count+y₀.count), ∀ d, _
  intro j d
  cases j using Fin.addCases with
  | left j =>
    have z := v.2.2 j d
    by_cases e : d=2 <;>
      simp only [together,move,InfiniteBox.shift,pairPlan,Fin.append_left,clock,e,↓reduceIte] <;>
      subst_vars <;> constructor <;> linarith
  | right j =>
    have z := w.2.2 j d
    by_cases e : d=2 <;>
      simp only [together,move,InfiniteBox.shift,pairPlan,Fin.append_right,Function.comp_apply,
        negateAxis,clock,e,↓reduceIte] <;> subst_vars <;> constructor <;> linarith

lemma doubled_width (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (w : Tendsto (fun i => (G i).a*(U i:ℝ)) φ (𝓝 (H/2))) :
    Tendsto (fun i => (G i).a*((U i+1+U i:ℕ):ℝ)) φ (𝓝 (2*H/2)) := by
  have t := (w.add v).add w
  rw [add_zero,add_halves] at t
  simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,show 2*H/2=H by ring] using t

#print axioms crossed_local
#print axioms together_inside
#print axioms doubled_width

end YMCS.Marked.InfiniteBox.Frozen
