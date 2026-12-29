import CrossoverCenters

/-!
# Exact finite reassembly and the invariance of a limiting hierarchy at rounding ties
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

def replaceRef (v w : Mesh 1) : Mesh 1 :=
  ⟨v.a,v.pos,w.sides,w.counts,v.ref,v.ref_count,v.nearest⟩

def pickWord (x : StateWord) (s : Finset (Fin x.count)) : StateWord :=
  ⟨Fintype.card s,⟨x.data.labels ∘ Marked.slots s,x.data.pos ∘ Marked.slots s⟩,
    x.upper.1.comp (Marked.slots s).injective,fun _ => x.upper.2 _⟩

lemma reassemble_word (l : ℕ) (x : StateWord) {v w : Mesh 1} (e : w.a = v.a) :
    sample l w x =
      Marked.assemble 1 (fun s => sample l (replaceRef v w) (pickWord x s))
        (fun i => Marked.shift v.a (beta 1 v.a) l w.ref v.ref (x.data.labels i)) := by
  simp only [sample,recordAt,InfiniteBox.round,e]
  have b := Marked.change_moment (N:=w.sides) v.a (beta 1 v.a) l w.ref v.ref x.data.labels
    (fun j d => (⌊x.data.pos j d / v.a⌋:ℤ)) (by norm_num : (0:ℝ) < 1)
  rw [mul_one] at b
  exact b

lemma unchanged_word (l : ℕ) (x : StateWord) (w : Mesh 1) :
    sample l w x = Marked.assemble 1 (fun s => sample l w (pickWord x s))
      (fun _ => 0) := by
  simpa only [Marked.shift,sub_self,zero_div,show replaceRef w w = w from rfl] using
    reassemble_word l x (v:=w) (w:=w) rfl

theorem recentered (a : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (e : ∀ᶠ i in φ, (H₁ i).a = (G i).a)
    (y : Choice.Converges φ (regulator l (fun i => replaceRef (G i) (H₁ i))) χ) :
    Choice.Converges φ (regulator l H₁) χ := by
  intro x
  have m (s : Finset (Fin x.count)) := y (pickWord x s)
  have u := Marked.assemble_limit (tendsto_const_nhds (x:=(1:ℝ))) m
    (fun j => reference_shift a e l (x.data.labels j))
  have v := Marked.assemble_limit (tendsto_const_nhds (x:=(1:ℝ))) m
    (fun _ => tendsto_const_nhds (x:=(0:ℂ)))
  have g := u.sub v
  rw [sub_self] at g
  have z := g.add (y x)
  rw [zero_add] at z
  refine z.congr' ?_
  filter_upwards [e] with i f
  simp only [regulator]
  rw [← unchanged_word,sub_add_cancel,← reassemble_word _ _ f]

#print axioms reassemble_word
#print axioms unchanged_word
#print axioms recentered

end YMCS.Marked.Corner.Clover
