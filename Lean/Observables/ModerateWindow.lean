import CrossoverMoments

/-!
# Physical aspect ratios pass to the cutoff through the iterated limit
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

def minSide (D : Period) := min (D 0) (min (D 1) (D 2))
def maxSide (D : Period) := max (D 0) (max (D 1) (D 2))
def most (w : Mesh 1) := max (number w 0) (max (number w 1) (number w 2))

def Moderate (φ : Filter α) (D : α → Period) (ρ : ℝ) :=
  Escape φ D ∧ Tendsto (fun i => maxSide (D i) / minSide (D i) *
    Real.exp (-(ρ * minSide (D i)))) φ (𝓝 0)

lemma between_counts (w : Mesh 1) (j : Axis) : number w j ∈ Set.Icc (shortest w) (most w) := by
  fin_cases j <;> simp [Set.mem_Icc, shortest, most]

lemma extremes (t : Tendsto G φ (approach thermalNode D)) :
    Tendsto (fun i => (G i).a * shortest (G i)) φ (𝓝 (minSide D)) ∧
    Tendsto (fun i => (G i).a * most (G i)) φ (𝓝 (maxSide D)) := by
  have b : Tendsto (thermalNode ∘ G) φ (𝓝 (0,D)) := tendsto_comap_iff.mp t
  have a (j : Axis) : Tendsto (fun i => (G i).a * number (G i) j) φ (𝓝 (D j)) :=
    tendsto_pi_nhds.mp b.snd_nhds j
  constructor
  · simpa only [minSide, shortest, Nat.cast_min, mul_min_of_nonneg _ _ (Mesh.pos _).le] using
      ((a 0).min ((a 1).min (a 2)))
  · simpa only [maxSide, most, Nat.cast_max, mul_max_of_nonneg _ _ (Mesh.pos _).le] using
      ((a 0).max ((a 1).max (a 2)))

lemma extremes_grow (e : Escape φ D₃) :
    Tendsto (fun i => minSide (D₃ i)) φ atTop ∧ Tendsto (fun i => maxSide (D₃ i)) φ atTop := by
  refine ⟨tendsto_atTop.2 fun b => ?_,tendsto_atTop_mono (fun i => le_max_left _ _) (e 0)⟩
  filter_upwards [(e 0).eventually (eventually_ge_atTop b),
    (e 1).eventually (eventually_ge_atTop b), (e 2).eventually (eventually_ge_atTop b)] with i a c d
  exact le_min a (le_min c d)

lemma Moderate.window (e : Moderate φ D₃ ρ)
    (t : ∀ i, Tendsto G₀ (η₀ i) (approach thermalNode (D₃ i))) :
    Window (φ.bind η₀) G₀ (shortest ∘ G₀) (most ∘ G₀) ρ := by
  have g := (extremes_grow e.1).1
  refine ⟨(Periodic.grows_bind e.1 G₀ t).1,bind_growth (fun i => (extremes (t i)).1) g,
    .of_forall (fun _ => between_counts _), bind_limit ?_ e.2⟩
  filter_upwards [g.eventually (eventually_gt_atTop 0)] with i a
  obtain ⟨u,v⟩ := extremes (t i)
  refine ((v.div u a.ne').mul (u.const_mul ρ).neg.rexp).congr' (.of_forall fun j => ?_)
  simp only [Pi.div_apply, Function.comp_apply, aspect, mul_div_mul_left _ _ (G₀ j).pos.ne']

#print axioms between_counts
#print axioms extremes
#print axioms extremes_grow
#print axioms Moderate.window

end YMCS.Marked.Corner.Clover
