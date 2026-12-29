import CrossoverStationary

/-!
# Each sector has a positive profile on the same finite spectral support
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

theorem InProfile.isolate (g : InProfile V₀ G T₀ h A₀ X₀)
    (a : h.S.proj p₀ X₀ = X₀) (w : X₀ ≠ 0) :
    Profiled V₀ G T₀ h A₀ (fun q => q p₀) := by
  obtain ⟨c,b,e⟩ := g
  have y := h.S.weight_pos p₀
  have k := pow_pos (norm_pos_iff.mpr w) 2
  refine ⟨fun x => c x * (h.S.weight p₀ / ‖X₀‖^2),fun x r =>
    mul_nonneg (b x r) (div_nonneg y.le k.le),?_⟩
  intro z q f
  have t := e z q f
  dsimp only at t ⊢
  rw [confined_norm h f.prob a] at t
  calc
    _ = curve A₀ z * (q p₀ / h.S.weight p₀ * ‖X₀‖^2) *
        (h.S.weight p₀ / ‖X₀‖^2) := by field_simp
    _ = _ := by
      rw [t,series,series,sum_mul]
      exact sum_congr rfl fun _ _ => by ring

theorem Family.sector (a : Family V₀ G l T₀ d₀ σ A₀)
    (h : Model l r n F ψ R₀) (i : Fin n) :
    Profiled V₀ G T₀ h A₀ (fun q => q i) := by
  by_cases w : ∃ z q, Spot V₀ G T₀ h z q ∧ q i ≠ 0
  · obtain ⟨z,q,b,u⟩ := w
    obtain ⟨H,d,e⟩ := b.attained
    have v := a.grows d.1
    obtain ⟨m,B,p,r,j⟩ := joint_witness h v e i
    exact (a.one h p).isolate (Batch.final_in h r)
      (live_vector h v p j (Complex.ofReal_ne_zero.mpr u))
  refine ⟨fun _ => 0,fun _ _ => le_rfl,?_⟩
  intro z q e
  have y : q i = 0 := by_contra fun f => w ⟨z,q,e,f⟩
  simp [series,y]

theorem Family.amplitudes (a : Family V₀ G l T₀ d₀ σ A₀)
    (h : Model l r n F ψ R₀) :
    ∃ c : Fin n → ℝ → ℝ, (∀ i x, x ∈ bases A₀ → 0 ≤ c i x) ∧
      ∀ z q, Spot V₀ G T₀ h z q → ∀ i,
        curve A₀ z * q i = series (bases A₀) (c i) z := by
  choose c y w using a.sector h
  exact ⟨c,y,fun z q e i => w i z q e⟩

#print axioms InProfile.isolate
#print axioms Family.sector
#print axioms Family.amplitudes

end YMCS.Marked.Corner.Clover
