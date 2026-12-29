import FrozenMixedRows

/-!
# Linear combinations of rows in a probability weighted Gram matrix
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

def gram (q : Fin n → ℝ) (Z : Fin n → ι → ℂ) (i j : ι) :=
  ∑ p, (q p:ℂ) * (conj (Z p j) * Z p i)

def applyRows (V : κ → ι → ℂ) (Z : Fin n → ι → ℂ) (p : Fin n) (i : κ) :=
  ∑ j, V i j * Z p j

def opposite (V : κ → ι → ℂ) (i : κ) (j : ι) := conj (V i j)

def twin (Z : Fin n → Fin m → ℂ) (p : Fin n) (i : Pairs m) :=
  conj (Z p i.2) * Z p i.1

lemma gram_pull (V : κ → ι → ℂ) (q : Fin n → ℝ) (Z : Fin n → ι → ℂ) :
    pull V (gram q Z) = gram q (applyRows V Z) := by
  funext i j
  simp only [Quantize.pull,FourStrip.contract,gram,applyRows,map_sum,map_mul,Finset.mul_sum]
  simp_rw [show ∀ a, (∑ b, ∑ p, V i a * conj (V j b) *
      ((q p:ℂ) * (conj (Z p b) * Z p a))) =
    ∑ p, ∑ b, V i a * conj (V j b) * ((q p:ℂ) * (conj (Z p b) * Z p a))
      from fun a => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype ι] in
lemma gram_flip (q : Fin n → ℝ) (Z : Fin n → ι → ℂ) :
    (fun i j => gram q Z j i) = gram q (opposite Z) := by
  funext i j
  simp only [gram,opposite,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma apply_flip (V : κ → ι → ℂ) (Z : Fin n → ι → ℂ) :
    applyRows (opposite V) (opposite Z) = opposite (applyRows V Z) := by
  funext p i
  simp only [applyRows,opposite,map_sum,map_mul]

lemma apply_twin (V : Fin s → Fin m → ℂ) (Z : Fin n → Fin m → ℂ) :
    applyRows (tensorRows V (opposite V)) (twin Z) = twin (applyRows V Z) := by
  funext p i
  simp only [applyRows,tensorRows,twin,opposite,Fintype.sum_prod_type,map_sum,map_mul,
    Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms gram_pull
#print axioms gram_flip
#print axioms apply_flip
#print axioms apply_twin

end YMCS.Marked.InfiniteBox.Frozen
