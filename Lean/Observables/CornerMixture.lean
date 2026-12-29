import CornerLinear

/-!
# Every periodic lattice cluster law is a probability mixture of the reference sectors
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
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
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

theorem Growing.nonnegative [φ.NeBot] (g : Growing φ G) (s : Scalar l r) (t : Theory l F ψ)
    (e : Represents F ψ R₀) (v : Converges φ (fun i => sample l (G i)) χ)
    (S : Sectors F ψ R₀ n) (w : RepresentsLaw F ψ D₀ χ) (i : Fin n) :
    0 ≤ D₀ (S.vec i) := by
  obtain ⟨m,_,R,c,b⟩ := Multiples.rows s t _ (S.joint i).1
  have a := row_tends s t R c
  change FourStrip.linear c (Quantized.rows F ψ R) = S.vec i at b
  rw [b] at a
  have k := a.inner ((density S D₀).continuous.continuousAt.tendsto.comp a) (𝕜:=ℂ)
  rw [density_own s t e] at k
  apply ge_of_tendsto k
  refine .of_forall fun k => ?_
  have y := g.positive s t e v (FourStrip.centered R k) c
  simp only [w.density s t e S] at y
  rw [Function.comp_apply,read_row]
  exact y


theorem Growing.mixture [φ.NeBot] (g : Growing φ G) (s : Scalar l r) (t : Theory l F ψ)
    (e : Represents F ψ R₀) (v : Converges φ (fun i => sample l (G i)) χ)
    (S : Sectors F ψ R₀ n) :
    ∃ q : Fin n → ℝ, Probability q ∧ χ = Choice.mixture S q := by
  obtain ⟨D,w,u⟩ := g.functional s t e v
  have k i := Complex.nonneg_iff.mp (g.nonnegative s t e v S w i)
  let q (i) := (D (S.vec i)).re
  have a (i) : (q i:ℂ) = D (S.vec i) := by
    apply Complex.ext
    · rfl
    exact (k i).2
  refine ⟨q,⟨fun i => (k i).1,?_⟩,?_⟩
  · unfold q
    rw [← Complex.re_sum,← map_sum,S.total,u,Complex.one_re]
  funext x
  rw [w.expand s t e S]
  simp only [Choice.mixture,a]


theorem Growing.sectors (g : Growing φ G) (s : Scalar l r) (t : Theory l F ψ)
    (e : Represents F ψ R₀) (S : Sectors F ψ R₀ n) (v : ↑V₀ ≤ φ) :
    ∃ q, Probability q ∧ Converges (↑V₀) (fun i => sample l (G i)) (Choice.mixture S q) := by
  obtain ⟨χ,a⟩ := g.cluster s v
  obtain ⟨q,b,c⟩ := (g.refine v).mixture s t e a S
  exact ⟨q,b,c ▸ a⟩

#print axioms Growing.nonnegative
#print axioms Growing.mixture
#print axioms Growing.sectors

end YMCS.Marked.Corner.Clover
