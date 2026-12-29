import AmplitudeColumns

/-!
# The grouped amplitudes are independent of the auxiliary lower count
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

theorem Family.rescale (a : Family V₀ G l T₀ d₀ σ A₀) (s : Scale (↑V₀) G T₁) :
    Family V₀ G l T₁ d₀ σ A₀ := by
  obtain ⟨U,w,c⟩ := s.window a.domain
  refine ⟨s,a.domain,a.list,a.tracks,?_⟩
  intro H z j
  obtain ⟨u,t⟩ := s.ratio j.1 2
  obtain ⟨v,x⟩ := s.ratio j.1 0
  obtain ⟨_,y⟩ := s.ratio j.1 1
  have f := tendsto_nhds_unique j.2.2 (Crossover.ratio_volume t x y)
  rw [f]
  refine ⟨mul_pos (mul_pos t.1 x.1) y.1,?_⟩
  refine (a.tracks.law w a.domain (s.fits c 2) (s.fits c 0) (s.fits c 1)
    (j.1.fits c 2) (j.1.fits c 0) (j.1.fits c 1) t x y).congr' ?_
  filter_upwards [j.2.1] with i b
  rw [Crossover.sheet,bulkWeight,b]
  rfl

theorem Amplitudes.rescale (b : Amplitudes V₀ G T₀ h A₀ C₁)
    (a : Family V₀ G l T₀ d₀ σ A₀) (s : Scale (↑V₀) G T₁) :
    Amplitudes V₀ G T₁ h A₀ C₁ := by
  obtain ⟨c,v⟩ := (a.rescale s).table h
  refine ⟨b.nn,fun z q g i => ?_⟩
  rw [v.price _ _ g]
  exact sum_congr rfl fun x e => congrArg (· * x^z) (b.unique v a (a.rescale s) i e).symm

lemma Amplitudes.upper (b : Amplitudes V₀ G T₀ h A₀ C₁)
    (a : Family V₀ G l T₀ d₀ σ A₀) (s : Scale (↑V₀) G T₁)
    (u : Peer (↑V₀) G H₁ T₁ C₀) (i : Fin n) :
    series (bases A₀) (C₁ i) C₀ ≤ (d₀:ℝ)*h.S.weight i := by
  have a' := a.rescale s
  obtain ⟨q,p,y⟩ := a'.law h u
  obtain ⟨_,w,_⟩ := u.1.window a.domain
  obtain ⟨_,_,_,q',_,_,_,g⟩ := window_passage w a.domain h (V₀:=V₀) le_rfl
  have j := Choice.mixture_injective h.scalar h.theory h.rep h.S
    (show mixture h.S q = mixture h.S q' from
      funext fun x => tendsto_nhds_unique (y x) (g.during x))
  rw [← (b.rescale a s).price _ _ p,j,tendsto_nhds_unique (a'.limits _ _ u).2 g.partition]
  exact (g.bounds i).2

#print axioms Family.rescale
#print axioms Amplitudes.rescale
#print axioms Amplitudes.upper

end YMCS.Marked.Corner.Clover
