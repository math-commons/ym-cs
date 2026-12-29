import OrderedOctet

/-!
# Ordered windows compare unnormalized expectations after passing to the limit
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

structure Reading (φ : Filter α) (G : α → Mesh 1) (h : Model l r n F ψ R₀)
    (Z : ℝ) (p : Fin n → ℝ) : Prop where
  prob : Probability p
  partition : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 Z)
  hierarchy : Converges φ (regulator l G) (mixture h.S p)

structure Distant (φ : Filter α) (G H : α → Mesh 1) (h : Model l r n F ψ R₀)
    (Z W : ℝ) (q p : Fin n → ℝ) : Prop where
  live : φ.NeBot
  windows : ∃ L U J K d σ,
    Window φ G L U (stretch d σ) ∧ Window φ H J K (stretch d σ) ∧
      Domain l d σ ∧ ∀ᶠ i in φ, U i ≤ J i
  spacing : ∀ᶠ i in φ, (H i).a = (G i).a
  ref : ∀ᶠ i in φ, (G i).ref = (H i).ref
  small : Reading φ G h Z q
  large : Reading φ H h W p

lemma Distant.grows (u : Distant φ G H₁ h D₁ D₂ q q₁) :
    Growing φ G ∧ Growing φ H₁ := by
  obtain ⟨_,_,_,_,_,_,a,b,_⟩ := u.windows
  exact ⟨a.growing,b.growing⟩

theorem Distant.paid (u : Distant φ G H₁ h D₁ D₂ q q₁)
    (a : B.Follows φ G Y) (p : B.Positive)
    (y : Tendsto (fun i => B.eight.lattice (B.eightSites (Y i)) (G i) l) φ (𝓝 z₀))
    (y' : Tendsto (fun i => B.eight.lattice (B.eightSites (Y i)) (H₁ i) l) φ (𝓝 z₁)) :
    D₂*z₁.re ≤ D₁*z₀.re := by
  haveI := u.live
  obtain ⟨_,_,_,_,_,σ,w,w',b,c⟩ := u.windows
  have t : Tendsto (fun x : ℝ => x/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  obtain ⟨_,⟨g,e⟩,k⟩ := (b.adequate.and (t.eventually p.inside)).exists
  have v := length_tends w.mesh g.pos σ
  have r := u.small.partition.mul ((Complex.continuous_re.tendsto _).comp y)
  have m := u.large.partition.mul ((Complex.continuous_re.tendsto _).comp y')
  have R := w'.ratio.mul ((w.cost b.rank b.rate).mul (w.ratio.mul r))
  rw [one_mul,one_mul,one_mul] at R
  refine le_of_tendsto_of_tendsto m R ?_
  filter_upwards [g.begins w.mesh,e.late v,a.room w.mesh (half_pos g.pos) k,
    shorter w.mesh g.pos,w.frame g e,w'.frame g e,w.fits g.pos,c,w.sides,w'.sides,
    u.spacing,u.ref] with i j z x y r₁ r₂ v₁ v₂ m₁ m₂ s f
  exact x.bridge j z y r₁ r₂ v₁ v₂ m₁ m₂ s f

#print axioms Distant.grows
#print axioms Distant.paid

end YMCS.Marked.Corner.Clover
