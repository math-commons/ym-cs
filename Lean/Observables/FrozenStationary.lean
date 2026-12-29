import FrozenPoint

/-!
# The simultaneous trace condition on arbitrary stationary word coordinates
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

def atoms (Z : Fin n → Fin m → ℂ) : Fin n → Grid m :=
  fun p i j => conj (Z p j) * Z p i

def values (S : Sectors F ψ R₀ n) (R : Fin m → StateWord) (p : Fin n) (i : Fin m) :=
  character S p (R i)

lemma coefficients_move (h : Model l r n F ψ R₀) (i : Fin n) (x : StateWord) (u : Period) :
    character h.S i (travel x u) = character h.S i x := by
  have w := h.transport x u 0
  rw [advance_zero] at w
  simp only [character,w]

theorem FixedRank.stationary [φ.NeBot] (d : FixedRank φ G l k)
    (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : Probability q) (y : Choice.Converges φ (firstVolume l G) (mixture h.S q))
    (b : R i₀ = empty) :
    Certified k i₀ q (atoms (values h.S R)) := by
  obtain ⟨u,p⟩ := reposition R
  let W (j : ℕ) (i : Fin m) := advance (travel (R i) u) j
  have e (j : ℕ) : W j i₀ = empty := by simp only [W,b,travel_blank,move_empty]
  refine Certified.limit (φ:=atTop) (M':=fun j => reflectAt h.S (W j)) ?_
    (.of_forall fun j => (p j).certify (e j) h v a y d)
  intro i j z
  have g := pure_time h i (travel (R j) u) (travel (R z) u)
  rw [coefficients_move h,coefficients_move h] at g
  exact g

#print axioms coefficients_move
#print axioms FixedRank.stationary

end YMCS.Marked.InfiniteBox.Frozen
