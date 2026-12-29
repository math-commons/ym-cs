import OrderedMoving

/-!
# The last cube above a prescribed bulk normalized partition value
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

def cubeAt (w : Mesh 1) (j : ℕ) := retile w (lengthOf j)

def highCubes (l : ℕ) (z : ℝ) (w : Mesh 1) :=
  {j : ℕ | z < bulkWeight l (cubeAt w j)}

def lastCube (l : ℕ) (z : ℝ) (w : Mesh 1) := sSup (highCubes l z w)

lemma cube_side_count (w : Mesh 1) (j : ℕ) (i : Axis) :
    number (cubeAt w j) i = lengthOf j := by
  have u : 2 ≤ lengthOf j := by unfold lengthOf;omega
  simp only [number,cubeAt,Five.Exterior.Slab.AlongTime.Pressure.retile,max_eq_right u]
  rfl

lemma cube_weight (w : Mesh 1) (l j : ℕ) :
    bulkWeight l (cubeAt w j) =
      Real.exp (Five.Exterior.Counts.diag (beta 1 w.a) l (lengthOf j)) := by
  rw [bulkWeight,cube_side_count,cube_side_count,cube_side_count]
  rfl

lemma cube_settles (a : Thermodynamic (beta 1 w.a) l k μ) :
    Tendsto (fun j => bulkWeight l (cubeAt w j)) atTop (𝓝 (k:ℝ)) := by
  have t : Tendsto lengthOf atTop atTop :=
    tendsto_atTop_mono (fun j => by change j ≤ lengthOf j;unfold lengthOf;omega) tendsto_id
  have e := (a.cubes.comp t).rexp
  rw [Real.exp_log (by exact_mod_cast a.rank : 0 < (k:ℝ))] at e
  exact e.congr fun j => (cube_weight w l j).symm

lemma high_bounded (a : Thermodynamic (beta 1 w.a) l k μ) (b : (k:ℝ) < C₀) :
    BddAbove (highCubes l C₀ w) := by
  obtain ⟨j,u⟩ := eventually_atTop.1 ((cube_settles a).eventually (gt_mem_nhds b))
  exact ⟨j,fun i e => le_of_not_gt fun g => (u i g.le).not_gt e⟩

lemma last_brackets (a : BddAbove (highCubes l C₀ w))
    (b : (highCubes l C₀ w).Nonempty) :
    C₀ < bulkWeight l (cubeAt w (lastCube l C₀ w)) ∧
    bulkWeight l (cubeAt w (lastCube l C₀ w+1)) ≤ C₀ :=
  ⟨Nat.sSup_mem b a,le_of_not_gt fun e => (Nat.lt_succ_self _).not_ge (le_csSup a
    (show lastCube l C₀ w + 1 ∈ highCubes l C₀ w from e))⟩

#print axioms cube_side_count
#print axioms cube_weight
#print axioms cube_settles
#print axioms high_bounded
#print axioms last_brackets

end YMCS.Marked.Corner.Clover
