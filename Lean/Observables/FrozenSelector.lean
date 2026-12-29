import FrozenChange

/-!
# Compress to the vacuum and one sector indicator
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

variable {Z₃ : Fin n → Fin m → ℂ}

open Quantize (tensorRows pull keep)
open FourStrip (contract)
variable {ι κ : Type} [Fintype ι] {V₁ : κ → ι → ℂ} {Z₄ : Fin n → ι → ℂ}
variable {V₂ : Fin s → Fin m → ℂ} {t₀ : Fin s}

def indicator (i p : Fin n) : Fin 2 → ℂ := ![1,if p = i then 1 else 0]

lemma reduce_to_one (h : Model l r n F ψ R₀) (i : Fin n) :
    ∃ (m : ℕ) (W : Fin (m+1) → StateWord) (U : Fin 2 → Fin (m+1) → ℂ),
      W 0 = empty ∧ Quantize.keep U 0 0 ∧ applyRows U (values h.S W) = indicator i := by
  let Y : Fin 2 → E := ![ψ empty,h.S.vec i]
  have p : ∀ j, CommonTime.invariant F (Y j) := by
    intro j
    fin_cases j
    · exact h.theory.vacuum.2
    · exact (h.S.joint i).1
  obtain ⟨m,W,U,b,u,a⟩ := Quantized.with_unit h.scalar h.theory p (t₀:=0) rfl
  refine ⟨m,W,U,b,u,?_⟩
  funext z j
  change Choice.sumAt (U j) W (character h.S z) = indicator i z j
  fin_cases j
  · unfold Quantize.keep at u
    simp [Choice.sumAt,u,ite_mul,b,h.unit,indicator]
  rw [← h.point_law z,← (Choice.law_of_integral h.S _).eval,a]
  change Choice.integrate h.S (Selected.point z) (h.S.vec i) = if z = i then 1 else 0
  rw [Choice.integral_vec h.scalar h.theory h.rep]
  by_cases e : z = i
  · simp [Selected.point,e]
  simp [Selected.point,e,Ne.symm e]

theorem FixedRank.indicator [φ.NeBot] (d : FixedRank φ G l k)
    (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : Probability q) (y : Choice.Converges φ (firstVolume l G) (mixture h.S q))
    (i : Fin n) : Certified k 0 q (atoms (Frozen.indicator i)) := by
  obtain ⟨_,_,_,b,u,t⟩ := reduce_to_one h i
  rw [← t]
  exact (d.stationary h v a y b).pull u

#print axioms reduce_to_one
#print axioms FixedRank.indicator

end YMCS.Marked.InfiniteBox.Frozen
