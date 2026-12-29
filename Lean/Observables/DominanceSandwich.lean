import DominanceBoth

/-!
# Sector by sector comparison at intermediate volumes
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

lemma joint_witness (h : Model l r n F ψ R₀)
    (v : Growing φ G)
    (y : Choice.Converges φ (regulator l G) (mixture h.S q)) (p : Fin n) :
    ∃ m, ∃ B : Batch (Fin m), B.Positive ∧ B.part F ψ = h.S.vec p ∧
      B.Attains φ G l (q p:ℂ) := by
  obtain ⟨m,R,a⟩ := Quantized.basis_rows h.scalar h.theory
  obtain ⟨c,b⟩ := a _ (h.S.joint p).1
  have u : (listBatch R c).Attains φ G l (sumAt c R (mixture h.S q)) := by
    refine ⟨_,(listBatch R c).follows v.1,?_⟩
    simp only [list_eval,sumAt]
    exact tendsto_finsetSum _ fun j _ => (y (R j)).const_mul _
  rw [← (Choice.law_of_integral h.S q).eval,b,Choice.integral_vec h.scalar h.theory h.rep] at u
  have w := list_future R c
  obtain ⟨e,g,s⟩ := w.locate
  refine ⟨m,_,s,?_,u.slide v e⟩
  rw [w.stationary h.scalar h.theory g,list_part,b]


lemma live_vector [φ.NeBot] (h : Model l r n F ψ R₀)
    (v : Growing φ G) (p : B.Positive) (u : B.Attains φ G l z)
    (a : z ≠ 0) : B.finalVector F ψ R₀ ≠ 0 := by
  have t := u.one h.scalar h.theory h.rep v p
  intro j
  unfold Batch.finalVector at j
  rw [j,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at t
  exact (pow_pos (norm_pos_iff.mpr a) 8).not_ge t

theorem Passage.bounds (g : Passage φ G h d₀ k D₁ q q₁) (i : Fin n) :
    (k:ℝ)*q i ≤ D₁*q₁ i ∧ D₁*q₁ i ≤ (d₀:ℝ)*h.S.weight i := by
  haveI := g.live
  obtain ⟨_,_,_,w,_⟩ := g.window
  by_cases a : q₁ i = 0
  · by_cases b : q i = 0
    · rw [a,b,mul_zero,mul_zero]
      exact ⟨le_rfl,mul_nonneg (Nat.cast_nonneg _) (h.S.weight_pos _).le⟩
    obtain ⟨m,B,p,e,u⟩ := witness h w.mesh g.before i
    haveI : (φ.bind expandAt).NeBot := Periodic.lift_live (.of_forall Periodic.expand_live)
    exact (g.one p).bounds g.first g.second (Batch.final_in h e)
      (live_vector h (tile_grows w.mesh) p u (Complex.ofReal_ne_zero.mpr b))
  obtain ⟨m,B,p,e,u⟩ := joint_witness h w.growing g.during i
  exact (g.one p).bounds g.first g.second (Batch.final_in h e)
    (live_vector h w.growing p u (Complex.ofReal_ne_zero.mpr a))

#print axioms joint_witness
#print axioms live_vector
#print axioms Passage.bounds

end YMCS.Marked.Corner.Clover
