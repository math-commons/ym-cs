import FrozenInteger

/-!
# Quantization along every rank that persists during refinement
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

lemma FixedRank.unique [φ.NeBot] (a : FixedRank φ G l k) (b : FixedRank φ G l s) :
    k = s := by
  obtain ⟨_,⟨_,p⟩,_,z⟩ := (a.and b).exists
  exact p.unique z

lemma rank_on (p : ThermalBound.Scalar l r) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (b : (V:Filter α) ≤ φ) : ∃ k, 0 < k ∧ k ≤ r ∧ FixedRank (↑V) G l k := by
  by_contra z
  have d : ∀ᶠ i in ↑V, ∀ k ∈ Set.Icc 1 r, ¬ ∃ μ, Thermodynamic (beta 1 (G i).a) l k μ := by
    apply (eventually_all_finite (Set.finite_Icc _ _)).mpr
    intro k h
    exact Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp
      (show ¬ FixedRank (↑V) G l k from fun a => z ⟨k,h.1,h.2,a⟩))
  obtain ⟨i,t,k,μ,g,h⟩ := (d.and ((Periodic.stable_late p v).filter_mono b)).exists
  exact t k ⟨h.rank,g⟩ ⟨μ,h⟩

theorem classify (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (b : (V:Filter α) ≤ φ) :
    ∃ k q, 0 < k ∧ k ≤ r ∧ FixedRank (↑V) G l k ∧ Probability q ∧ Counts k q ∧
      Choice.Converges (↑V) (firstVolume l G) (mixture h.S q) := by
  obtain ⟨k,w,t,d⟩ := rank_on h.scalar v b
  obtain ⟨q,a,y⟩ := Periodic.volume_first h v V b
  exact ⟨k,q,w,t,d,a,d.counts h (v.mono_left b) a y,y⟩

lemma eventual_of_ultra {P : α → Prop}
    (e : ∀ V : Ultrafilter α, ↑V ≤ φ → ∀ᶠ i in ↑V, P i) : ∀ᶠ i in φ, P i := by
  by_contra h
  haveI := frequently_iff_neBot.mp (not_eventually.mp h)
  obtain ⟨V,u⟩ := Ultrafilter.exists_le (φ ⊓ principal {i | ¬ P i})
  have d : ∀ᶠ i in ↑V, ¬ P i := (u.trans inf_le_right) (mem_principal_self _)
  obtain ⟨_,a,b⟩ := (d.and (e V (u.trans inf_le_left))).exists
  exact a b

theorem compatible (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : Probability q) (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) :
    ∀ᶠ i in φ, ∃ k μ, k ≤ r ∧ Thermodynamic (beta 1 (G i).a) l k μ ∧ Counts k q := by
  apply eventual_of_ultra
  intro V b
  obtain ⟨k,_,t,d⟩ := rank_on h.scalar v b
  have z := d.counts h (v.mono_left b) a (fun x => (y x).mono_left b)
  filter_upwards [d] with i w
  obtain ⟨μ,u⟩ := w
  exact ⟨k,μ,t,u,z⟩

#print axioms FixedRank.unique
#print axioms rank_on
#print axioms classify
#print axioms eventual_of_ultra
#print axioms compatible

end YMCS.Marked.InfiniteBox.Frozen
