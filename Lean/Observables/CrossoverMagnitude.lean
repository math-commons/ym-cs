import CrossoverStates

/-!
# Common positive spectral bases for all octet limits in all periodic states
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

theorem Family.magnitude (a : Family V₀ G l T₀ d₀ σ A₀) (h : Model l r n F ψ R₀)
    (p : B.Positive) :
    Profiled V₀ G T₀ h A₀ (fun q => B.four.magnitude h q) := by
  obtain ⟨U,w,e⟩ := a.scale.inside a.domain
  have v := a.scale.spacing
  have b := B.follows v
  have y₁ := Cylinder.length_top
  have t : Tendsto (fun i => BoxControl.length i/2) atTop atTop :=
    y₁.atTop_div_const (by norm_num)
  have c : ∀ᶠ x in atTop, ∀ i, Clear (B.eight.plan i) (periods x x x) :=
    eventually_all.mpr fun i => large_clear (p.eight i)
  obtain ⟨L,⟨g,k⟩,m,n⟩ := ((y₁.eventually a.domain.adequate).and
    ((t.eventually p.inside).and c)).exists
  rw [cube_side] at n
  obtain ⟨C,u⟩ := b.probe w a.domain g k m n
  have l₀ := a.tracks.grid w a.domain (a.scale.room a.scale e 2)
    (a.scale.room a.scale e 0) (a.scale.room a.scale e 1)
  obtain ⟨q,j,y⟩ := Crossover.Grid.peers a.scale e l₀ w a.domain u
  refine ⟨q,fun x z => (j x z).1,?_⟩
  intro z r h₁
  obtain ⟨H,r₀,y₀⟩ := h₁.attained
  have i := a.grows r₀.1
  have s := b.peer r₀.1
  have o := (s.pair i.1 0).pair i.1 1
  have f := o.joint p.four h h₁.prob i y₀
  have j₁ := (a.limits _ _ r₀.1).2.mul ((Complex.continuous_re.tendsto _).comp f)
  rw [Complex.ofReal_re] at j₁
  have v₁ := (y _ _ r₀.1).congr' (b.measure_mark w e a.scale r₀ g.pos m l)
  exact tendsto_nhds_unique j₁ v₁

#print axioms Family.magnitude

end YMCS.Marked.Corner.Clover
