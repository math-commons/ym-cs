import FrozenNoise

/-!
# Convergence from eventual small steps, without a summability hypothesis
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

open Periodic (RealTest Readings Partial Reads few Agrees)
variable {W₀ : Fin n → StateWord} {j₀ : Fin n} {V₀ : α → Partial j₀}
variable {T : RealTest S j₀ W₀}

variable {C₀ : Code r T} {z₀ : ℝ} {u₀ : α → ℝ}

variable {δ : ℝ} {A₁ : ℕ → StateWord → ℂ} {V₁₀ : ℕ → Partial j₀}

lemma eventual_constant {γ : Type} {f : ℕ → γ} (u : ∀ᶠ i in atTop, f (i+1) = f i) :
    ∃ q, ∀ᶠ i in atTop, f i = q := by
  obtain ⟨N,z⟩ := eventually_atTop.1 u
  refine ⟨f N,eventually_atTop.2 ⟨N,fun i h => ?_⟩⟩
  induction i, h using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (z i hi).trans ih

theorem Robust.steps (w : Robust C₀ δ) (p : 0 < δ)
    (d : DiscreteLaws r atTop A₁ S) (b : Reads atTop A₁ W₀ V₁₀) :
    (∃! q, q ∈ candidates n r ∧ Choice.Converges atTop A₁ (mixture S q)) ↔
      ∀ᶠ i in atTop, dist (C₀.read (V₁₀ (i+1))) (C₀.read (V₁₀ i)) < δ := by
  constructor
  · rintro ⟨_,⟨_,y⟩,_⟩
    have z := C₀.limit b y
    have u := (z.comp (tendsto_add_atTop_nat 1)).dist z
    rw [dist_self] at u
    exact u.eventually (gt_mem_nhds p)
  intro h
  have z := w.agree p d b (u₀:=fun i => C₀.read (V₁₀ (i+1))) h
  obtain ⟨q,e⟩ := eventual_constant (f:=fun i => C₀.guess (C₀.read (V₁₀ i))) z
  obtain ⟨i,u,t⟩ := (e.and (C₀.late d b)).exists
  have a : q ∈ candidates n r := u ▸ t.1
  exact (C₀.unique d b).mpr ⟨_,C₀.limit b ((C₀.recognize d b a).mpr e)⟩

theorem Code.small_steps (C : Code r T)
    (d : DiscreteLaws r atTop A₁ S) (b : Reads atTop A₁ W₀ V₁₀) :
    (∃! q, q ∈ candidates n r ∧ Choice.Converges atTop A₁ (mixture S q)) ↔
      Tendsto (fun i => dist (C.read (V₁₀ (i+1))) (C.read (V₁₀ i))) atTop (𝓝 0) := by
  constructor
  · rintro ⟨_,⟨_,y⟩,_⟩
    have z := C.limit b y
    have u := (z.comp (tendsto_add_atTop_nat 1)).dist z
    rwa [dist_self] at u
  obtain ⟨δ,p,w⟩ := C.robust
  exact fun e => (w.steps p d b).mpr (e.eventually (gt_mem_nhds p))

#print axioms eventual_constant
#print axioms Robust.steps
#print axioms Code.small_steps

end YMCS.Marked.InfiniteBox.Frozen
