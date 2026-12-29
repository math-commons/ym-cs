import FrozenCandidates

/-!
# Volume first cluster laws range over a finite set of mixtures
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

def DiscreteLaws (r : ℕ) (φ : Filter α) (A : α → StateWord → ℂ) (S : Sectors F ψ R₀ n) :=
  ∀ V : Ultrafilter α, ↑V ≤ φ → ∃ q ∈ candidates n r,
    Choice.Converges (↑V) A (mixture S q)

lemma DiscreteLaws.admits (a : DiscreteLaws r φ A S) : Periodic.Admits φ A S := by
  intro V v
  obtain ⟨q,p,y⟩ := a V v
  exact ⟨q,p.1,y⟩

theorem volume (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    DiscreteLaws r φ (firstVolume l G) h.S := by
  intro V u
  obtain ⟨k,q,p,d,_,a,z,y⟩ := classify h v u
  exact ⟨q,⟨a,k,p,d,z⟩,y⟩

theorem FixedRank.single (d : FixedRank φ G l 1) (h : Model l r n F ψ R₀)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (b : (V:Filter α) ≤ φ) :
    ∃ i, Choice.Converges (↑V) (firstVolume l G) (character h.S i) := by
  obtain ⟨k,q,_,_,w,a,z,y⟩ := classify h v b
  have e : k = 1 := w.unique (d.filter_mono b)
  subst k
  obtain ⟨i,rfl⟩ := z.pure a
  rw [h.point_law] at y
  exact ⟨i,y⟩

theorem DiscreteLaws.realized [φ.NeBot] (a : DiscreteLaws r φ A h.S)
    (y : Choice.Converges φ A χ) : ∃! q, q ∈ candidates n r ∧ χ = mixture h.S q := by
  obtain ⟨V,b⟩ := Ultrafilter.exists_le φ
  obtain ⟨q,p,z⟩ := a V b
  have e : χ = mixture h.S q := funext fun x => tendsto_nhds_unique ((y x).mono_left b) (z x)
  exact ⟨q,⟨p,e⟩,fun _ t => Choice.mixture_injective h.scalar h.theory h.rep h.S
    (t.2.symm.trans e)⟩

#print axioms DiscreteLaws.admits
#print axioms volume
#print axioms FixedRank.single
#print axioms DiscreteLaws.realized

end YMCS.Marked.InfiniteBox.Frozen
