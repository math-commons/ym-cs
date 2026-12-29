import ModerateSaturation

/-!
# The continuum first law throughout an exponential range of aspect ratios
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

theorem Moderate.order (e : Moderate φ D₃ (stretch d₀ σ)) (p : Domain l d₀ σ)
    (h : Model l r n F ψ R₀) (f : Replicas.Profile l P₁) (b : 0 < μ)
    (c : Fast (Stress.rect P₁) z₃ d₀ (pref d₀) μ) :
    Choice.Converges φ (Periodic.realBox l D₃) (Choice.mean l) := by
  let η (i : α) : Filter (Mesh 1) := approach thermalNode (D₃ i)
  have t (i : α) : Tendsto id (η i) (approach thermalNode (D₃ i)) := tendsto_id
  have w := e.window t
  have z := (cube_echo f b c e.1 t).saturates w p h
  intro x
  refine from_bind ?_ (w.at_upper p h z x)
  filter_upwards [Periodic.late_fixed e.1 empty, Periodic.fixed_many l e.1 id t x] with i y a
  exact ⟨((Torus.Continuum.thermal_limit one_pos (l:ℤ) one_pos).1.2 _ y.1).1,a⟩

def RealLimit (l : ℕ) (ρ : ℝ) :=
  ∀ {α : Type} {φ : Filter α} {D : α → Period}, Moderate φ D ρ →
    ∀ {m : ℕ} {Y : α → Locations m} {ξ : Locations m}, Tendsto Y φ (𝓝 ξ) →
    Function.Injective ξ → ∀ p : Fin m → Label,
    Tendsto (fun i => physical l ⟨p,Y i⟩ (D i)) φ (𝓝 (plane l ⟨p,ξ⟩))

theorem from_fast (h : Model l r n F ψ R₀) (f : Replicas.Profile l P₁) (a : 0 < d₀)
    (c : Fast (Stress.rect P₁) z₃ d₀ (pref d₀) μ) (g : 0 < σ) (v : d₀*σ < μ) :
    RealLimit l (stretch d₀ σ) := by
  have p : Domain l d₀ σ := ⟨a,g,restart f a c g v⟩
  have b : 0 < μ := lt_trans (by positivity) v
  intro α φ D e m Y ξ u t j
  obtain ⟨w,y⟩ := Choice.upward (P:=⟨j,ξ⟩) t
  rw [plane_translate l (P:=⟨j,ξ⟩) t w]
  exact (Periodic.real_moving h e.1 u y).read (e.order p h f b c)

theorem real_limit (s : Scalar l r) : ∃ ρ, 0 < ρ ∧ RealLimit l ρ := by
  obtain ⟨V,N,I,C,A,x,b⟩ := (InfiniteBox.construct s).2.2
  obtain ⟨_,_,_,h,_⟩ := Selected.build s b
  obtain ⟨P,z,d,μ,f,a,_,u,c⟩ := s
  have v : 0 < (d:ℝ) := by exact_mod_cast a
  have g : 0 < μ/2/(d:ℝ) := by positivity
  exact ⟨_,stretch_pos a g, from_fast h f a c g (by
    rw [mul_div_cancel₀ _ v.ne']; exact half_lt_self u)⟩

#print axioms Moderate.order
#print axioms from_fast
#print axioms real_limit

end YMCS.Marked.Corner.Clover
