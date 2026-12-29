import DominancePartition

/-!
# No rank loss forces agreement with the reference plane for all volume first moments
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

open Corner.Clover (sharp_domination no_loss)
variable {d₀ : ℕ} {m₀ m₁ : Fin n → ℕ}

theorem FixedRank.reference (d : FixedRank φ G l k) (s : ThermalBound.Scalar l k)
    (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    Choice.Converges φ (firstVolume l G) (Choice.mean l) := by
  intro x
  rw [tendsto_iff_ultrafilter]
  intro V w
  obtain ⟨q,a,y⟩ := Periodic.volume_first h v V w
  have e := no_loss h a (v.mono_left w) y (k:=k) (d.filter_mono w) s
  rw [(Choice.reference h.scalar h.theory h.rep h.S).2,← e]
  exact y x

theorem FixedRank.moving (d : FixedRank φ (fun i => (O i).grid) l k)
    (s : ThermalBound.Scalar l k) (h : Model l r n F ψ R₀)
    (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (b : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (a : Function.Injective ξ) (p : Fin m → Label) :
    Tendsto (fun i => planeMesh l p ξ (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  obtain ⟨u,e⟩ := Choice.upward (P:=⟨p,ξ⟩) a
  rw [plane_translate l (P:=⟨p,ξ⟩) a u]
  exact (Periodic.first_moving h v b e).read (d.reference s h v)

theorem exact_counts (h : Model l r n F ψ R₀) :
    ∃ (d : ℕ) (m : Fin n → ℕ), (∀ j, ThermalBound.Scalar l j ↔ d ≤ j) ∧
      Partition h.S d m ∧ d ≤ r := by
  obtain ⟨d,u,s⟩ := Quantized.least h.scalar
  obtain ⟨m,e,y⟩ := Quantized.sharp_partition s h.theory h.rep h.S
  exact ⟨d,m,s,⟨e,y⟩,u⟩

#print axioms FixedRank.reference
#print axioms FixedRank.moving
#print axioms exact_counts

end YMCS.Marked.InfiniteBox.Frozen
