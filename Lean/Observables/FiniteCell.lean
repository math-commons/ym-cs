import FiniteSweep

/-!
# Identification on a closed rank interval from finitely many dilation values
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

open Five.Exterior.Counts.Crossover (series_unique curve_series multiplicity longer bases_pos)
variable {C₁ C₂ : Fin n → ℝ → ℝ}

variable {T₁ : α → ℕ}

variable {L₁ U₁ : α → ℕ} {w' : Mesh 1}
variable {m₁ m₂ m₃ m₄ : ℕ}

open Five.Exterior.Counts.Crossover (volumeAt)

variable {x₀ : StateWord}
open Choice (character)

variable {J₀ J₁ : α → ℂ}

open Five.Exterior.Counts.Crossover (Least)

variable {q₂ q₃ : Fin n → ℝ} {W₀ : α → Mesh 1}

open Five.Exterior.Counts.Crossover (monoSum monoSum_eq spectrumSet spectrumSet_mem
  spectrumSet_card spectrumSet_eq finite_curve)
variable {A₁ : Fin d₀ → ℝ≥0}

variable {q₄ : Fin n → ℝ} {k₁ : ℕ}

def Matched (V : Ultrafilter α) (G : α → Mesh 1) (U : Ultrafilter ι) (H : ι → Mesh 1)
    (h : Model l r n F ψ R₀) (j d : ℕ) :=
  ∀ m : ℕ, ∀ pm : 0 < m, m < d → ∃ Z b,
    Reading (↑V) (replicateBox l G j pm) h Z b ∧ Reading (↑U) (replicateBox l H j pm) h Z b

lemma Sweep.matching (a : Sweep V₀ G h t A₀ C₁) (b : Sweep V₁ G₀ h t A₁ C₂)
    (u : Matched V₀ G V₁ G₀ h t d₀) :
    curve A₀ = curve A₁ ∧ ∀ z i, series (bases A₀) (C₁ i) z = series (bases A₁) (C₂ i) z := by
  have check (m : ℕ) (p : 0 < m) (v : m < d₀) :
      curve A₀ m = curve A₁ m ∧
      response V₀ G h (curve A₀ m) = response V₁ G₀ h (curve A₁ m) := by
    obtain ⟨Z,e,r,s⟩ := u m p v
    have x := a.copies m p
    have y := b.copies m p
    have z := tendsto_nhds_unique x.partition r.partition
    have w := tendsto_nhds_unique y.partition s.partition
    refine ⟨z.trans w.symm,?_⟩
    exact (x.select r.hierarchy).trans (y.select s.hierarchy).symm
  have e := a.one_less b (fun m p v => (check m (by omega) v).1)
  refine ⟨e,a.full.recover b.full e ?_⟩
  intro m p v i
  have t : (0:ℝ) < m := by exact_mod_cast p
  rw [← a.values _ t,← b.values _ t,portion,portion,(check m p v).2,(check m p v).1]

theorem Sweep.identify (a : Sweep V₀ G h t A₀ C₁) (b : Sweep V₁ G₀ h t A₁ C₂)
    (u : Matched V₀ G V₁ G₀ h t d₀) :
    Set.EqOn (response V₀ G h) (response V₁ G₀ h) (Set.Ioo (t:ℝ) (t+1:ℝ)) := by
  obtain ⟨e,v⟩ := a.matching b u
  intro Z p
  obtain ⟨z,y,g,w⟩ := a.toTraceArc.cell t a.start p
  have f : curve A₁ z = Z := e ▸ g
  have x : 0 < Z := (Nat.cast_nonneg t).trans_lt p.1
  funext i
  apply mul_left_cancel₀ x.ne'
  change portion V₀ G h i Z = portion V₁ G₀ h i Z
  rw [w,v,← b.values z y,f]

#print axioms Sweep.matching
#print axioms Sweep.identify

end YMCS.Marked.Corner.Clover
