import ModerateWindow

/-!
# All fixed time replications recover the same integer after cutoff removal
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
open Five.Exterior.Counts hiding series
variable {H₁ : α → Mesh 1} {T₀ : α → ℕ} {A₀ : Fin d₀ → ℝ≥0}
variable {C₀ : ℝ}

variable {D₂ : ℝ}

variable {ι : Type} {η : Filter ι} {V₁ : Ultrafilter ι}
variable {c₁ : ι → ℝ → ℝ} {c₂ : ℝ → ℝ}
variable {u₁ : ι → (Fin n → ℝ) → ℝ} {u₂ : (Fin n → ℝ) → ℝ}

variable {O' : α → Observation 1 m}

variable {D₃ : α → Period} {η₀ : α → Filter ι} {G₀ : ι → Mesh 1}
open Five.Exterior.LimitRank (Fast pref)

variable {P₁ : Period → ℝ} {z₃ : ℝ}
open Five.Exterior.Counts (reading)

lemma extended_cube (b : 0 < μ) (c : Fast (Stress.rect P₁) z₃ d₀ (pref d₀) μ)
    (g : 0 < m) :
    Tendsto (fun x : ℝ => Real.exp (Stress.rect P₁ (m*x) x x - z₃*(m*x*x*x)))
      atTop (𝓝 (d₀:ℝ)) := by
  have h : Tendsto (fun x : ℝ => -μ * x) atTop atBot := by
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop b)
  have u := (Real.tendsto_exp_atBot.comp h).const_mul (pref d₀)
  rw [mul_zero] at u
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ u)
  filter_upwards [c m,eventually_ge_atTop (0:ℝ)] with x j p
  have a : x ≤ m*x := le_mul_of_one_le_left p (by exact_mod_cast g)
  rw [Real.norm_eq_abs]
  exact j _ ⟨a,le_rfl⟩ _ ⟨le_rfl,a⟩ _ ⟨le_rfl,a⟩

def Echo (φ : Filter α) (G : α → Mesh 1) (U : α → ℕ) (l d : ℕ) (z : ℝ) :=
  ∀ m : ℕ, 0 < m → Tendsto (fun i => reading (G i) l z (U i) (U i) (U i) m)
    φ (𝓝 (d:ℝ))

lemma cube_echo (f : Replicas.Profile l P₁) (b : 0 < μ)
    (c : Fast (Stress.rect P₁) z₃ d₀ (pref d₀) μ) (e : Escape φ D₃)
    (t : ∀ i, Tendsto G₀ (η₀ i) (approach thermalNode (D₃ i))) :
    Echo (φ.bind η₀) G₀ (most ∘ G₀) l d₀ z₃ := by
  intro m g
  have v := (extremes_grow e).2
  refine bind_limit ?_ ((extended_cube b c g).comp v)
  filter_upwards [v.eventually (eventually_gt_atTop 0)] with i a
  have w : Tendsto (thermalNode ∘ G₀) (η₀ i) (𝓝 (0,D₃ i)) := tendsto_comap_iff.mp (t i)
  have y := (extremes (t i)).2
  exact reading_limit (G:=G₀) (N:=most ∘ G₀) (H:=most ∘ G₀) (J:=most ∘ G₀)
    f w.fst_nhds a a a y y y z₃ g

#print axioms extended_cube
#print axioms cube_echo

end YMCS.Marked.Corner.Clover
