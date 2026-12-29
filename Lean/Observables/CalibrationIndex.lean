import CalibrationExtend

/-!
# Locating the correct interval without a supplied lattice rank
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

open Periodic (RealTest Readings few Reads)
variable {R₁ : Fin n → StateWord}

variable {P₀ : Calibration d₀ p₀} {B₀ : InputData d₀ p₀}
variable {T₂ : RealTest h.S p₀ R₁}

def intervalIndex (l : ℕ) (w : Mesh 1) (z : ℝ) : ℕ :=
  if lastCube l (middle ⌊z⌋₊) w = 0 then ⌊z⌋₊+1 else ⌊z⌋₊

lemma rank_above (a : Thermodynamic (beta 1 w.a) l k μ) (e : t < k) :
    lastCube l (middle t) w = 0 := by
  apply Nat.sSup_of_not_bddAbove
  have u := (middle_in (le_refl t) e).2
  rintro ⟨N,p⟩
  obtain ⟨j,v,b⟩ := ((eventually_gt_atTop N).and
    ((cube_settles a).eventually (lt_mem_nhds u))).exists
  exact v.not_ge (p (show j ∈ highCubes l (middle t) w from b))

lemma Refinement.crossing (a : Refinement V₀ G h d₀ k q) (b : k ≤ t) (u : t < d₀) :
    ∀ᶠ i in (V₀:Filter α), lastCube l (middle t) (G i) ≠ 0 := by
  have g := middle_in b u
  filter_upwards [(clock_late a.least a.fine a.rank g.1 g.2).eventually
      (eventually_gt_atTop 0)] with i p
  intro e
  simp [clocks,e] at p

lemma choose_floor {Y : α → ℝ} (a : Tendsto Y (↑V₀) (𝓝 D₁)) (p : 0 < D₁)
    (b : D₁ ≤ d₀) : ∃ t : ℕ, (∀ᶠ i in (V₀:Filter α), ⌊Y i⌋₊ = t) ∧
      D₁ ∈ Set.Icc (t:ℝ) (t+1:ℝ) := by
  have e : ∀ᶠ i in (V₀:Filter α), 0 < Y i := a.eventually (lt_mem_nhds p)
  have g : ∀ᶠ i in (V₀:Filter α), Y i < (↑(d₀+1:ℕ):ℝ) :=
    a.eventually (gt_mem_nhds (by push_cast;linarith))
  have w : ∀ᶠ i in (V₀:Filter α), ∃ j ∈ Set.Iic d₀, ⌊Y i⌋₊ = j := by
    filter_upwards [e,g] with i v f
    exact ⟨_,Nat.le_of_lt_succ ((Nat.floor_lt v.le).mpr f),rfl⟩
  obtain ⟨t,_,x⟩ := (Set.finite_Iic d₀).frequently_exists.mp w.frequently
  have z := Ultrafilter.frequently_iff_eventually.mp x
  refine ⟨t,z,ge_of_tendsto a ?_,le_of_tendsto a ?_⟩
  · filter_upwards [e,z] with i y r
    rw [← r]
    exact Nat.floor_le y.le
  filter_upwards [z] with i r
  rw [← r]
  exact (Nat.lt_floor_add_one _).le

#print axioms rank_above
#print axioms Refinement.crossing
#print axioms choose_floor

end YMCS.Marked.Corner.Clover
