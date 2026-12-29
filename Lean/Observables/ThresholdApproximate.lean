import ThresholdValue

/-!
# Arbitrarily accurate large cube witnesses including both endpoints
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

def CloseCube (l : ℕ) (z : ℝ) (w : Mesh 1) (R ε : ℝ) :=
  ∃ j : ℕ, R ≤ w.a*j ∧ dist (bulkWeight l (cubeAt w j)) z < ε

lemma rank_close (t : Thermodynamic (beta 1 w.a) l k μ) (R ε : ℝ) (e : 0 < ε) :
    CloseCube l k w R ε := by
  have g := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop w.pos
  exact ((g.eventually (eventually_ge_atTop R)).and
    (Metric.tendsto_nhds.mp (cube_settles t) ε e)).exists

theorem threshold_close (a : Least l d₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (d : FixedRank φ G l k) (u : (k:ℝ) ≤ C₀) (q : C₀ ≤ d₀) (R ε : ℝ) (e : 0 < ε) :
    ∀ᶠ i in φ, CloseCube l C₀ (G i) R ε := by
  rcases u.eq_or_lt with rfl|p
  · exact d.mono fun _ x => by obtain ⟨_,t⟩ := x; exact rank_close t R ε e
  let z := (C₀ - min ((C₀-k)/2) (ε/2))
  have b : (k:ℝ) < z := by
    unfold z
    linarith [min_le_left ((C₀-k)/2) (ε/2)]
  have t : z < C₀ := sub_lt_self _ (lt_min (by linarith) (by positivity))
  have r : dist z C₀ ≤ ε/2 := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr t)]
    unfold z
    linarith [min_le_right ((C₀-k)/2) (ε/2)]
  have f := t.trans_le q
  filter_upwards [(clock_late a v d b f).eventually (eventually_ge_atTop R),
    Metric.tendsto_nhds.mp (clock_value a v d b f) _ (half_pos e)] with i h y
  refine ⟨clocks l z G i,h,?_⟩
  exact (dist_triangle _ z _).trans_lt ((add_lt_add_of_lt_of_le y r).trans_eq (add_halves ε))

def qualifies (l : ℕ) (z : ℝ) (w : Mesh 1) (j : ℕ) :=
  CloseCube l z w j (1/(j+1:ℝ))

def precisionAt (l : ℕ) (z : ℝ) (w : Mesh 1) :=
  Nat.findGreatest (qualifies l z w) ⌊w.a⁻¹⌋₊

lemma precision_tends (a : Least l d₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (d : FixedRank φ G l k) (u : (k:ℝ) ≤ C₀) (q : C₀ ≤ d₀) :
    Tendsto (fun i => precisionAt l C₀ (G i)) φ atTop ∧
    ∀ᶠ i in φ, qualifies l C₀ (G i) (precisionAt l C₀ (G i)) := by
  have y : Tendsto (fun i => (G i).a) φ (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨v,.of_forall fun i => (G i).pos⟩
  have r := tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp y)
  have c (j : ℕ) : ∀ᶠ i in φ, qualifies l C₀ (G i) j :=
    threshold_close a v d u q _ _ (by positivity)
  constructor
  · refine tendsto_atTop.2 fun n => ?_
    filter_upwards [r.eventually (eventually_ge_atTop n),c n] with i b h
    exact Nat.le_findGreatest b h
  filter_upwards [c 0] with i h
  exact Nat.findGreatest_spec (Nat.zero_le _) h

#print axioms rank_close
#print axioms threshold_close
#print axioms precision_tends

end YMCS.Marked.Corner.Clover
