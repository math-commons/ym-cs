import CrossoverSector

/-!
# Equality of bulk partition limits determines equality of the entire local law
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

lemma Family.positive (a : Family V₀ G l T₀ d₀ σ A₀) (z : ℝ) : 0 < curve A₀ z := by
  let i : Fin d₀ := ⟨0,a.domain.rank⟩
  have y : (A₀ i:ℝ)^z = 1 := by rw [a.list.2 i rfl]; simp
  exact lt_of_lt_of_le (show 0 < (A₀ i:ℝ)^z by rw [y];exact zero_lt_one)
    (single_le_sum (f:=fun j => (A₀ j:ℝ)^z) (fun j _ => Real.rpow_nonneg (A₀ j).prop _)
      (mem_univ i))

lemma Family.series_eq (a : Family V₀ G l T₀ d₀ σ A₀)
    (p : 0 < C₀) (q : 0 < D₂) (e : curve A₀ C₀ = curve A₀ D₂) (c : ℝ → ℝ) :
    series (bases A₀) c C₀ = series (bases A₀) c D₂ := by
  by_cases w : C₀ = D₂
  · rw [w]
  have y : ∀ j, A₀ j = 0 ∨ A₀ j = 1 := by
    rcases lt_or_gt_of_ne w with u|u
    · exact a.list.flat p u e
    exact a.list.flat q u e.symm
  apply sum_congr rfl
  intro x b
  obtain ⟨f,g⟩ := mem_erase.mp b
  obtain ⟨i,_,rfl⟩ := mem_image.mp g
  rcases y i with t|t
  · exact (f (by rw [t];rfl)).elim
  simp [t]

theorem Family.identify (a : Family V₀ G l T₀ d₀ σ A₀) (b : Spot V₀ G T₀ h C₀ q)
    (c : Spot V₀ G T₀ h D₂ q₁) (e : curve A₀ C₀ = curve A₀ D₂) : q = q₁ := by
  obtain ⟨_,p,_⟩ := b.attained
  obtain ⟨_,u,_⟩ := c.attained
  funext i
  obtain ⟨f,_,g⟩ := a.sector h i
  apply mul_left_cancel₀ (a.positive C₀).ne'
  exact (g _ _ b).trans ((a.series_eq (a.limits _ _ p.1).1
    (a.limits _ _ u.1).1 e f).trans ((g _ _ c).symm.trans
      (congrArg (· * q₁ i) e.symm)))

#print axioms Family.positive
#print axioms Family.series_eq
#print axioms Family.identify

end YMCS.Marked.Corner.Clover
