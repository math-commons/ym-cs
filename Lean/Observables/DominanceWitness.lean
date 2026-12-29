import DominanceSector

/-!
# Build a surviving reflected test for each visible sector of the refining state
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

lemma reassemble (z' : α → ℂ) (f' : α × ℕ → ℂ) (y : Tendsto z' φ (𝓝 z))
    (a : ∀ᶠ i in φ, Tendsto f' (expandAt i) (𝓝 (z' i))) :
    Tendsto f' (φ.bind expandAt) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε p => eventually_bind.mpr ?_
  filter_upwards [a,Metric.tendsto_nhds.mp y _ (half_pos p)] with i e g
  filter_upwards [Metric.tendsto_nhds.mp e _ (half_pos p)] with j w
  exact (dist_triangle (f' j) (z' i) z).trans_lt ((add_lt_add w g).trans_eq (add_halves ε))

lemma list_reads (s : Scalar l r) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) χ) (R : Fin m → StateWord) (c : Fin m → ℂ) :
    (listBatch R c).Attains (φ.bind expandAt) (tiled G) l (sumAt c R χ) := by
  have u := tile_grows v
  refine ⟨_,(listBatch R c).follows u.1,?_⟩
  simp only [list_eval,sumAt]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  exact reassemble _ (fun w => regulator l (tiled G) w (R i)) (y (R i))
    (Periodic.tile_words s v (R i))

lemma witness (h : Model l r n F ψ R₀)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) (p : Fin n) :
    ∃ m, ∃ B : Batch (Fin m), B.Positive ∧ B.part F ψ = h.S.vec p ∧
      B.Attains (φ.bind expandAt) (tiled G) l (q p:ℂ) := by
  obtain ⟨m,R,a⟩ := Quantized.basis_rows h.scalar h.theory
  obtain ⟨c,b⟩ := a _ (h.S.joint p).1
  have u := list_reads h.scalar v y R c
  rw [← (Choice.law_of_integral h.S q).eval,b,Choice.integral_vec h.scalar h.theory h.rep] at u
  have w := list_future R c
  obtain ⟨e,g,s⟩ := w.locate
  refine ⟨m,_,s,?_,u.slide (tile_grows v) e⟩
  rw [w.stationary h.scalar h.theory g,list_part,b]

#print axioms reassemble
#print axioms list_reads
#print axioms witness

end YMCS.Marked.Corner.Clover
