import DominanceReference

/-!
# A sharp trace inequality for the volume first octet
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

theorem Batch.Follows.reference [φ.NeBot] (a : B.Follows φ G Y)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (d : FixedRank φ G l k)
    (y : Tendsto (fun i => B.eight.frozen (B.eightSites (Y i)) (G i) l) φ (𝓝 z))
    (g : Start l d₀ σ H) (u : Enough d₀ (σ*H))
    (b : ∀ i, Inside (B.plan i) (fun _ => H/2))
    (c : ∀ i, Clear (B.eight.plan i) (fun _ => H)) :
    (k:ℝ)*z.re ≤ Dominance.price d₀ (σ*H) * ‖B.eight.finite l (fun _ => H)‖ := by
  have e := length_tends v g.pos σ
  have f := (a.eight_tends v).cube l v g.pos c
  refine le_of_tendsto_of_tendsto (((Complex.continuous_re.tendsto _).comp y).const_mul (k:ℝ))
    ((((Dominance.price_cont d₀).tendsto _).comp e).mul f.norm) ?_
  filter_upwards [d,g.begins v,u.late e,a.room v (half_pos g.pos) b,shorter v g.pos]
    with i t j w o r₀
  obtain ⟨_,h⟩ := t
  exact o.dominates h j w r₀

theorem Batch.Follows.sharp [φ.NeBot] (a : B.Follows φ G Y)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (d : FixedRank φ G l k)
    (y : Tendsto (fun i => B.eight.frozen (B.eightSites (Y i)) (G i) l) φ (𝓝 z))
    (p : B.Positive) (s : Scalar l r) :
    (k:ℝ)*z.re ≤ (r:ℝ)*‖B.eight.limit l‖ := by
  obtain ⟨d₀,σ,e,t,j,u⟩ := Five.Exterior.Counts.physical s
  have m := Cylinder.length_top
  have g := (Dominance.tends e).comp (m.const_mul_atTop j)
  have f := B.eight.cubes s p.eight
  have w : ∀ᶠ n in atTop, ∀ i, Clear (B.eight.plan i) (periods n n n) :=
    eventually_all.mpr fun i => large_clear (p.eight i)
  have b : Tendsto (fun n => BoxControl.length n / 2) atTop atTop :=
    m.atTop_div_const (by norm_num)
  refine le_trans (b:=(d₀:ℝ)*‖B.eight.limit l‖) (ge_of_tendsto (g.mul f.norm) ?_)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast t) (norm_nonneg _))
  filter_upwards [m.eventually u,m.eventually (Dominance.enough_late e j),w,
    b.eventually p.inside] with n e₀ g₀ w₀ b₀
  rw [cube_side] at w₀ ⊢
  exact a.reference v d y e₀ g₀ b₀ w₀

#print axioms Batch.Follows.reference
#print axioms Batch.Follows.sharp

end YMCS.Marked.Corner.Clover
