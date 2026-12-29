import ThresholdCube

/-!
# Finding large cubes above any level below the continuum multiplicity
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

def extendedValue (P : Period → ℝ) (z : ℝ) (m : ℕ) (L : ℝ) :=
  Real.exp (Stress.rect P (m*L) L L - z*(m*L*L*L))

def lowerValue (P : Period → ℝ) (z : ℝ) (m : ℕ) (L : ℝ) :=
  Real.log (extendedValue P z 1 L) - Real.log (extendedValue P z m L) / m

lemma lower_fixed (f : Replicas.Profile l P₁) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : 0 < H) (z : ℝ) (p : 0 < m) :
    Tendsto (fun i => deficitBound (G i) l z (lengthOf (Discrete.initial G H i)) m)
      φ (𝓝 (lowerValue P₁ z m H)) := by
  let N i := lengthOf (Discrete.initial G H i)
  have c : Stress.tracks (fun i => (G i).a) φ N H := by
    unfold Stress.tracks N
    simpa only [one_mul] using length_tends v y 1
  have a (n : ℕ) (b : 0 < n) := (reading_limit f v y y y c c c z b).log (Real.exp_pos _).ne'
  exact (a 1 one_pos).sub ((a m p).div_const (m:ℝ))

lemma lower_level (p : 0 < d₀) (b : 0 < μ)
    (g : Fast (Stress.rect P₁) z₃ d₀ (pref d₀) μ) (u : 0 < C₀) (q : C₀ < d₀) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ L : ℝ in atTop, Real.log C₀ < lowerValue P₁ z₃ m L := by
  have e : 0 < (d₀:ℝ) := by exact_mod_cast p
  have t := tendsto_const_nhds (x:=Real.log d₀) |>.sub
    (tendsto_natCast_atTop_atTop.const_div_atTop (Real.log d₀))
  rw [sub_zero] at t
  obtain ⟨m,a,i⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (t.eventually (lt_mem_nhds (Real.log_lt_log u q)))).exists
  have h := ((extended_cube b g one_pos).log e.ne').sub
    (((extended_cube b g a).log e.ne').div_const (m:ℝ))
  exact ⟨m,a,h.eventually (lt_mem_nhds i)⟩

theorem high_large (a : Least l d₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : 0 < C₀) (q : C₀ < d₀) (R : ℝ) :
    ∀ᶠ i in φ, ∃ j ∈ highCubes l C₀ (G i), R ≤ (G i).a * j := by
  obtain ⟨P,z,d,μ,f,j,c,b,g⟩ := (a d₀).mpr le_rfl
  have e := le_antisymm c ((a d).mp ⟨P,z,d,μ,f,j,le_rfl,b,g⟩)
  subst d
  obtain ⟨m,p,t⟩ := lower_level j b g u q
  obtain ⟨H,y,i,r⟩ := (t.and ((eventually_gt_atTop 0).and (eventually_gt_atTop (2*R)))).exists
  filter_upwards [(lower_fixed f v i z p).eventually (lt_mem_nhds y),
    (show Tendsto (fun i => (G i).a * Discrete.initial G H i) φ (𝓝 (H/2))
      from half_tracks v i).eventually (lt_mem_nhds (by linarith : R < H/2))] with s h w
  refine ⟨Discrete.initial G H s,?_,w.le⟩
  change C₀ < bulkWeight l (cubeAt _ _)
  rw [cube_weight,← Real.log_lt_log_iff u (Real.exp_pos _),Real.log_exp]
  exact h.trans_le (echo_lower _ _ _ (by unfold lengthOf;omega) p)

#print axioms lower_fixed
#print axioms lower_level
#print axioms high_large

end YMCS.Marked.Corner.Clover
