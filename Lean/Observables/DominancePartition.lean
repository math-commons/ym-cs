import DominanceWeights

/-!
# All sufficiently late lattice multiplicities are subcounts of the reference ones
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

def Partition (S : Sectors F ψ R₀ n) (d : ℕ) (m : Fin n → ℕ) :=
  (∑ i, m i) = d ∧ ∀ i, 0 < m i ∧ S.weight i = (m i:ℝ) / d

def Subcounts (m : Fin n → ℕ) (k : ℕ) (q : Fin n → ℝ) :=
  ∃ c : Fin n → ℕ, c ≤ m ∧ (∑ i, c i) = k ∧ ∀ i, q i = (c i:ℝ) / k

lemma FixedRank.subcounts [φ.NeBot] (d : FixedRank φ G l k)
    (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : Probability q) (y : Choice.Converges φ (firstVolume l G) (mixture h.S q))
    (s : ThermalBound.Scalar l d₀) (g : Partition h.S d₀ m₀) :
    Subcounts m₀ k q := by
  obtain ⟨_,_,t⟩ := d.exists
  obtain ⟨c,b,e⟩ := (d.counts h v a y).partition a
  have o : 0 < (d₀:ℝ) := by
    obtain ⟨_,_,_,_,_,p,u,_⟩ := s
    exact_mod_cast p.trans_le u
  refine ⟨c,fun i => ?_,b,fun i => ?_⟩
  · have w := sharp_domination h a v y d s i
    rw [← e,(g.2 i).2,mul_div_cancel₀ _ o.ne'] at w
    exact_mod_cast w
  rw [e,mul_div_cancel_left₀ _ (by exact_mod_cast t.rank.ne' : (k:ℝ) ≠ 0)]

theorem kept (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : Probability q) (y : Choice.Converges φ (firstVolume l G) (mixture h.S q))
    (s : ∀ j, ThermalBound.Scalar l j ↔ d₀ ≤ j) (g : Partition h.S d₀ m₀) :
    ∀ᶠ i in φ, ∃ k μ, k ≤ d₀ ∧ Thermodynamic (beta 1 (G i).a) l k μ ∧ Subcounts m₀ k q := by
  apply eventual_of_ultra
  intro V w
  have u := (s d₀).mpr le_rfl
  obtain ⟨k,_,b,d⟩ := rank_on u v w
  have z := d.subcounts h (v.mono_left w) a (fun x => (y x).mono_left w) u g
  filter_upwards [d] with i t
  obtain ⟨μ,e⟩ := t
  exact ⟨k,μ,b,e,z⟩

#print axioms FixedRank.subcounts
#print axioms kept

end YMCS.Marked.InfiniteBox.Frozen
