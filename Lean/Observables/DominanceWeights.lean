import DominanceWitness

/-!
# Each sector can lose multiplicity, and none can gain it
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

theorem dominated [φ.NeBot] (h : Model l r n F ψ R₀) (q₀ : Probability q)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) (d : FixedRank φ G l k)
    (p : Fin n) : (k:ℝ)*q p ≤ (r:ℝ)*h.S.weight p := by
  by_cases a : q p = 0
  · rw [a,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (h.S.weight_pos _).le
  obtain ⟨m,B,b,e,u⟩ := witness h v y p
  haveI : (φ.bind expandAt).NeBot := Periodic.lift_live (.of_forall Periodic.expand_live)
  have z := u.one h.scalar h.theory h.rep (tile_grows v) b
  have j : B.finalVector F ψ R₀ ≠ 0 := by
    intro j
    unfold Batch.finalVector at j
    rw [j,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at z
    exact (pow_pos (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr a)) 8).not_ge z
  exact (Batch.first_bound b h q₀ v y d).bound q₀ (Batch.final_in h e) j

theorem sharp_domination [φ.NeBot] (h : Model l r n F ψ R₀) (q₀ : Probability q)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) (d : FixedRank φ G l k)
    (s : Scalar l d₀) (p : Fin n) : (k:ℝ)*q p ≤ (d₀:ℝ)*h.S.weight p :=
  dominated (⟨s,h.theory,h.rep,h.S⟩ : Model l d₀ n F ψ R₀) q₀ v y d p

theorem no_loss [φ.NeBot] (h : Model l r n F ψ R₀) (q₀ : Probability q)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) (mixture h.S q)) (d : FixedRank φ G l k)
    (s : Scalar l k) : q = h.S.weight := by
  obtain ⟨_,_,t⟩ := d.exists
  have b := (Choice.reference h.scalar h.theory h.rep h.S).1
  have g (i) (_ : i ∈ univ) : q i ≤ h.S.weight i :=
    le_of_mul_le_mul_left (sharp_domination h q₀ v y d s i)
      (by exact_mod_cast t.rank : 0 < (k:ℝ))
  exact funext fun i => (sum_eq_sum_iff_of_le g).mp (q₀.2.trans b.2.symm) i (mem_univ _)

#print axioms dominated
#print axioms sharp_domination
#print axioms no_loss

end YMCS.Marked.Corner.Clover
