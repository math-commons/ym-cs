import FrozenFaces

/-!
# Transport the opposing pair through the volume-first limit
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

lemma lift_tracks (u : Clover.Tracks φ G a Z₀)
    (y : Tendsto (fun i => (G i).a * (S₀ i:ℝ)) φ (𝓝 H)) :
    Clover.Tracks φ G (move a H) (fun i => liftTicks (Z₀ i) (S₀ i)) := by
  intro j d
  by_cases k : d=2
  · subst d
    simpa only [move,InfiniteBox.shift,clock,liftTicks,if_true,Int.cast_add,Int.cast_natCast,
      mul_add] using (u j 2).add y
  simpa [move,InfiniteBox.shift,clock,liftTicks,k] using u j d

lemma combine_tracks (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : Clover.Tracks φ G a Z₀) (w : Clover.Tracks φ G a' Z₂)
    (y : Tendsto (fun i => (G i).a * (S₀ i:ℝ)) φ (𝓝 H)) :
    Clover.Tracks φ G (pairPlan 2 (move a H) a') (fun i => combine (Z₀ i) (Z₂ i) (S₀ i)) := by
  intro j d
  cases j using Fin.addCases with
  | left j =>
    simpa only [combine,pairPlan,Fin.append_left] using lift_tracks u y j d
  | right j =>
    simp only [combine,pairPlan,Fin.append_right,Function.comp_apply,Clover.negateAxis,reverseTick]
    by_cases p : d=2
    · have z := (w j d).neg.sub v
      rw [sub_zero] at z
      simp only [p,if_true,Int.cast_sub,Int.cast_neg,Int.cast_one,mul_sub,mul_neg,mul_one]
      subst d
      exact z
    simp only [p,if_false]
    exact w j d

theorem first_card (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) χ) (x₀ y₀ : StateWord)
    {X : α → Fin (x₀.count + y₀.count) → Axis → ℤ}
    (u : Clover.Tracks φ G (pairPlan 2 x₀.data y₀.data) X) :
    Tendsto (fun i => frozenValue l (G i) (pairPlan 2 x₀.data y₀.data) (X i)) φ
      (𝓝 (χ (cardPair x₀ y₀))) := by
  let w := clock (((Multiples.room y₀).choose:ℝ)/3)
  have e : (cardPair x₀ y₀).data = InfiniteBox.shift (pairPlan 2 x₀.data y₀.data) w := by
    simp only [cardPair,FourStrip.panel,NNReal.coe_zero,move_zero]
    rfl
  have a := (cardPair x₀ y₀).upper
  rw [e] at a
  have q : (⟨_,InfiniteBox.shift (pairPlan 2 x₀.data y₀.data) w,a⟩ : StateWord) =
      cardPair x₀ y₀ := by simp only [← e];rfl
  rw [← q]
  exact (Periodic.first_tracking h v u a).read y

#print axioms lift_tracks
#print axioms combine_tracks
#print axioms first_card

end YMCS.Marked.InfiniteBox.Frozen
