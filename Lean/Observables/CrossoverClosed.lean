import CrossoverMagnitude

/-!
# A positive spectral expansion with one bounded reading is closed under limits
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

variable {D₂ : ℝ}

variable {ι : Type} {η : Filter ι} {V₁ : Ultrafilter ι}
variable {c₁ : ι → ℝ → ℝ} {c₂ : ℝ → ℝ}
variable {u₁ : ι → (Fin n → ℝ) → ℝ} {u₂ : (Fin n → ℝ) → ℝ}

lemma series_extract (U : Ultrafilter ι) (A : Fin d₀ → ℝ≥0)
    (c : ι → ℝ → ℝ)
    (y : ∀ᶠ i in (U:Filter ι), (∀ x ∈ bases A, 0 ≤ c i x) ∧ series (bases A) (c i) 1 ≤ C₀) :
    ∃ b : ℝ → ℝ, (∀ x ∈ bases A, 0 ≤ b x) ∧
      ∀ z : ℝ, Tendsto (fun i => series (bases A) (c i) z) (↑U) (𝓝 (series (bases A) b z)) := by
  have e (x : ℝ) : ∃ b : ℝ, x ∈ bases A → 0 ≤ b ∧
      Tendsto (fun i => c i x) (↑U) (𝓝 b) := by
    by_cases h : x ∈ bases A
    · have f : ∀ᶠ i in (U:Filter ι), c i x ∈ Set.Icc (0:ℝ) (C₀/x) := by
        filter_upwards [y] with i g
        refine ⟨g.1 x h,(le_div_iff₀ (Crossover.bases_pos _ _ h)).mpr ?_⟩
        have s := single_le_sum (f:=fun t => c i t * t^(1:ℝ)) (fun j v =>
          mul_nonneg (g.1 j v) (Real.rpow_nonneg (Crossover.bases_pos _ _ v).le _)) h
        rw [Real.rpow_one] at s
        exact s.trans g.2
      obtain ⟨b,r,t⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=C₀/x)).ultrafilter_le_nhds
        (U.map (fun i => c i x)) (le_principal_iff.mpr f)
      exact ⟨b,fun _ => ⟨r.1,t⟩⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose b g using e
  exact ⟨b,fun x h => (g x h).1,fun z =>
    tendsto_finsetSum (bases A) (fun x h => (g x h).2.mul_const (x^z))⟩

theorem Family.closed [η.NeBot] (a : Family V₀ G l T₀ d₀ σ A₀)
    (b : ∀ᶠ i in η, Profiled V₀ G T₀ h A₀ (u₁ i))
    (w : ∀ q, Probability q → Tendsto (fun i => u₁ i q) η (𝓝 (u₂ q))) :
    Profiled V₀ G T₀ h A₀ u₂ := by
  obtain ⟨q,e⟩ := a.first h
  have y (i : ι) : ∃ c : ℝ → ℝ, Profiled V₀ G T₀ h A₀ (u₁ i) →
      (∀ x ∈ bases A₀, 0 ≤ c x) ∧
      ∀ z q, Spot V₀ G T₀ h z q → curve A₀ z * u₁ i q = series (bases A₀) c z := by
    by_cases r : Profiled V₀ G T₀ h A₀ (u₁ i)
    · exact ⟨_,fun _ => r.choose_spec⟩
    exact ⟨0,fun d => (r d).elim⟩
  choose c g using y
  let U := Ultrafilter.of η
  have v := Ultrafilter.of_le η
  have j := (w q e.prob).const_mul (curve A₀ 1)
  have k : ∀ᶠ i in η, (∀ x ∈ bases A₀, 0 ≤ c i x) ∧
      series (bases A₀) (c i) 1 ≤ curve A₀ 1*u₂ q + 1 := by
    filter_upwards [b,j.eventually_lt_const (lt_add_one _)] with i d f
    exact ⟨(g i d).1,((g i d).2 _ _ e).symm.le.trans f.le⟩
  obtain ⟨c',p,t⟩ := series_extract U A₀ c (k.filter_mono v)
  refine ⟨c',p,?_⟩
  intro z r m
  have l := ((w r m.prob).const_mul (curve A₀ z)).mono_left v
  exact tendsto_nhds_unique (l.congr' ((b.filter_mono v).mono fun i d =>
    (g i d).2 z r m)) (t z)

#print axioms series_extract
#print axioms Family.closed

end YMCS.Marked.Corner.Clover
