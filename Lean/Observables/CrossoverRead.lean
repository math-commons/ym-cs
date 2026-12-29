import CrossoverOctet

/-!
# Read the marked profile in a second box with matching local prescription
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

open InfiniteBox.Space InfiniteBox.Multiples
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {u v : Period} {T : ℝ}
variable {z : ℂ}
variable {V₀ : Ultrafilter α} {φ₀ : Filter α}
open scoped ComplexOrder

open InfiniteBox.Choice (sumAt Converges reflection)
open InfiniteBox.Quantized (rows)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ} {χ : StateWord → ℂ}
variable {Z : α → Fin m → Axis → ℤ}

open InfiniteBox.Choice (RepresentsLaw tests density density_own read_row row_tends Probability mixture)
variable {D₀ : E →ₗ[ℂ] ℂ} {S : Sectors F ψ R₀ n}

open Dominance (oct Squared Enough)
open Freeze (Supported With law)
open Five.Exterior.Counts (Thermodynamic Ready)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Periodic (frozenValue firstVolume)
open Selected (Model)
variable {k t k₀ : ℕ} {σ μ M : ℝ} {q : Fin n → ℝ}
variable {h : Model l r n F ψ R₀}

open InfiniteBox.Frozen (FixedRank)
variable {d₀ : ℕ}

variable {p₀ : Fin n} {X₀ : E}

open Periodic (expandAt tiled regulator tile_grows)

open Dominance (stretchCost Frame)
open Five.Exterior.Counts (stretch toll)
variable {L₀ U₀ : α → ℕ} {ρ : ℝ} {q₁ : Fin n → ℝ}

variable {H₀ : ℝ}

variable {D₁ : ℝ}

variable {z₀ z₁ : ℂ}

open Frozen (Partition)
variable {m₀ : Fin n → ℕ} {O : α → Observation 1 m} {ξ : Locations m}

open Five.Exterior.Counts.Crossover (Scale Peer ListBound curve bases series BoundedOn
  innerLength markAt Probe)
open Five.Exterior.Counts
variable {H₁ : α → Mesh 1} {T₀ : α → ℕ} {A₀ : Fin d₀ → ℝ≥0}
variable {C₀ : ℝ}

def Together (φ : Filter α) (G H : α → Mesh 1) (T : α → ℕ) (z : ℝ) :=
  Peer φ G H T z ∧ ∀ᶠ i in φ, (G i).ref = (H i).ref

lemma Batch.test_same (B : Batch I) (X : B.Sites) (l : ℕ)
    {w' : Mesh 1} (a : w'.a = w.a) (b : w.ref = w'.ref) :
    B.test X w l = B.test X w' l := by
  funext u
  simp only [Batch.test,word,field,a,b]

omit [Fintype I] in
lemma Batch.Follows.peer (a : B.Follows φ G Y) (b : Peer φ G H₁ T₀ C₀) :
    B.Follows φ H₁ Y := by
  intro i j d
  refine (a i j d).congr' ?_
  filter_upwards [b.2.1] with k e
  rw [e]

theorem Batch.Follows.measure_mark (a : B.Follows φ G Y)
    (w : Window φ G (innerLength G T₀) U₀ (stretch d₀ σ))
    (e : ∀ᶠ i in φ, T₀ i ≤ U₀ i) (p : Scale φ G T₀)
    (b : Together φ G H₁ T₀ C₀) (u : 0 < H)
    (y : ∀ i, Inside (B.plan i) (fun _ => H/2)) (l : ℕ) :
    markAt l G (B.octant Y G l H) (Crossover.count H₁ 2)
      (Crossover.count H₁ 0) (Crossover.count H₁ 1) =ᶠ[φ]
      (fun i => bulkWeight l (H₁ i) * (B.eight.lattice (B.eightSites (Y i)) (H₁ i) l).re) := by
  have q := eventually_all.mpr fun j => (p.room b.1.1 e j).1.above
  filter_upwards [b.1.2.1,b.2,a.room w.mesh (half_pos u) y,
    w.fits (half_pos u),q] with i t j h g o
  have m (k) : Discrete.initial G (H/2) i < number (H₁ i) k := by
    have z := o k
    unfold Crossover.count at z
    unfold lengthOf at g
    omega
  rw [markAt,octant,B.test_same _ _ t j,← t]
  exact h.oct_mesh _ _ m

#print axioms Batch.test_same
#print axioms Batch.Follows.peer
#print axioms Batch.Follows.measure_mark

end YMCS.Marked.Corner.Clover
