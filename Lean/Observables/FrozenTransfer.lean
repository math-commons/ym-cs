import FrozenJoint

/-!
# Pass the simultaneous trace test through a refinement with fixed lattice rank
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

def FixedRank (φ : Filter α) (G : α → Mesh 1) (l k : ℕ) :=
  ∀ᶠ i in φ, ∃ μ, Thermodynamic (beta 1 (G i).a) l k μ

lemma charts (a : ∀ j, Aligned φ G l U (fun i => probe (G i) l (R j)) (R j) 1) :
    ∀ᶠ i in φ, Freeze.Charted 2 (U i) (fun j => probe (G i) l (R j)) := by
  filter_upwards [eventually_all.mpr (fun j => (a j).within)] with i b
  exact ⟨fun j => (b j).1,fun j => (b j).2⟩

set_option maxHeartbeats 650000 in
theorem Octant.certify [φ.NeBot] (b : Octant R) (u : R i₀ = empty)
    (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : Probability q) (y : Choice.Converges φ (firstVolume l G) (mixture h.S q))
    (d : FixedRank φ G l k) :
    Certified k i₀ q (reflectAt h.S R) := by
  obtain ⟨H,p,g,t⟩ := b.align v l
  let U := Discrete.initial G H
  let L := fun i j => probe (G i) l (R j)
  let D := fun i => beta 1 (G i).a
  let P := fun i => FrozenRank.short (D i) l (U i) (L i)
  let Q := fun i => FrozenRank.long (D i) l (U i) (L i)
  have e (j z) : Tendsto (fun i => Quantize.rate k (P i) j z) φ
      (𝓝 (Quantize.rate k (marginal q (reflectAt h.S R)) j z)) := by
    have c := (t j).start (t z) h v y
    rw [map_one,one_mul,one_mul,← reflect_sum] at c
    exact c.const_mul _
  refine Quantize.Fits.limit (P':=fun i => Quantize.rate k (P i))
    (Q':=fun i => Quantize.rate k (fun j z => P i z j)) (D':=fun i => Quantize.rate k (Q i))
    e (fun i j => e j i) ?_ ?_
  · intro j z
    have f (o : Pairs m) := (t o.1).cross (t o.2) v (g o.2) (Discrete.half_tracks v p)
    have c := (f j).remote (f z) h v a y
    rw [Quantize.rate,reflect_joint h q R g]
    exact c.const_mul _
  filter_upwards [d,charts t] with i d₀ c
  obtain ⟨_,w⟩ := d₀
  exact FrozenRank.volume w c (i₀:=i₀) (by simp only [L,u,probe_blank])

#print axioms charts
#print axioms Octant.certify

end YMCS.Marked.InfiniteBox.Frozen
