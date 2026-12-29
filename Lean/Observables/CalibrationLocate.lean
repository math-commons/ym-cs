import CalibrationGraph

/-!
# Every point of the limiting graph has the unique sector response on its cell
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

lemma inspect_refinement {W : Ultrafilter Bench} (a : Least l d₀)
    (b : (W:Filter Bench) ≤ inspections l t) (h : Model l r n F ψ R₀) :
    ∃ k q, k ≤ t ∧ Refinement W Prod.fst h d₀ k q ∧
      Scale (↑W) (cubesAt Prod.fst Prod.snd) (fun i => i.2+1) := by
  obtain ⟨e,f,u⟩ := inspect_iff.mp (tendsto_id.mono_right b)
  obtain ⟨k,q,_,_,g⟩ := refine_law h e a (V₀:=W) le_rfl
  exact ⟨k,q,g.below.mpr u,g,cube_scale e f⟩

theorem graph_point (a : Least l d₀) (b : t < d₀)
    (w : (B₀,q) ∈ limitGraph d₀ t T₂) :
    ∃ (W : Ultrafilter Bench) (k : ℕ) (p : Fin n → ℝ) (A : Fin d₀ → ℝ≥0)
      (c : Fin n → ℝ → ℝ), k ≤ t ∧ Refinement W Prod.fst h d₀ k p ∧
      Sweep W Prod.fst h t A c ∧ sampleLimits T₂ A (response W Prod.fst h) = B₀.1 ∧
        Occurs W Prod.fst h B₀.2 q := by
  obtain ⟨W,y,u⟩ := mapClusterPt_iff_ultrafilter.mp w.1
  obtain ⟨k,p,g,e,s⟩ := inspect_refinement a y h
  obtain ⟨A,c,f⟩ := e.sweep g b
  obtain ⟨Z,v,r⟩ := read_scale s h
  have i : Z = B₀.2 := tendsto_nhds_unique r.partition u.fst_nhds.snd_nhds
  have j : v = q := tendsto_nhds_unique (r.decoded T₂) u.snd_nhds
  subst Z v
  refine ⟨W,k,p,A,c,g,e,f,?_,_,_,s,.of_forall fun _ => rfl,r⟩
  exact tendsto_nhds_unique (f.samples T₂) u.fst_nhds.fst_nhds

theorem graph_unique (a : Least l d₀) (b : t < d₀)
    (w : (B₀,q) ∈ limitGraph d₀ t T₂) (y : (B₀,q₁) ∈ limitGraph d₀ t T₂) : q = q₁ := by
  obtain ⟨_,_,_,_,_,p,r,s,v,z⟩ := graph_point a b w
  obtain ⟨_,_,_,_,_,p',r',s',v',z'⟩ := graph_point a b y
  have e := r.closed_cell r' p p' b (s.matched s' T₂ (v.trans v'.symm)) w.2
  exact z.respond.symm.trans (e.trans z'.respond)

#print axioms inspect_refinement
#print axioms graph_point
#print axioms graph_unique

end YMCS.Marked.Corner.Clover
