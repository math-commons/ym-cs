import RateRelative

/-!
# Alternative sorted rate lists on the same spacing schedule
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r : ℕ} {h : Model l r n F ψ R₀} {p₀ i₀ : Fin n} {R : Fin n → StateWord}
open Periodic (RealTest regulator)
variable {D : RealTest h.S p₀ R} {q₀ : Fin n → ℝ}
variable {A₀ : Fin d → ℝ≥0} {C₀ : Fin n → ℝ → ℝ}
variable {W : α → Mesh 1}

variable {J₀ : α → ℂ} {x₀ : StateWord}
variable {O : α → Observation 1 m} {ξ : Locations m} {u₀ : Period}
variable (P : Parameters d D)

open Periodic (expandAt tiled firstVolume)
open Discrete (number from_bind bind_limit)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Five.Exterior.Counts (Thermodynamic)
variable {μ : ℝ} {w : Mesh 1}

open Five.Exterior.Counts.Crossover (level count longer_volume)
variable {U₀ : Fin d → ℝ}

variable {u v z₁ : α → ℝ} {B C : ℝ → Fin m → ℝ}

open Asymptotics

structure Candidate (φ : Filter α) (G : α → Mesh 1) (f : Mesh 1 → ℝ)
    (B : ℝ → Fin m → ℝ) : Prop where
  mono : ∀ a, Monotone (B a)
  nn : ∀ a j, 0 ≤ B a j
  small : ∀ j, Tendsto (fun i => B (G i).a j) φ (𝓝 0)
  match_cubes : ∀ V : Ultrafilter α, ↑V ≤ φ → ∀ T : α → ℕ,
    Tendsto (fun i => (G i).a * T i) (↑V) atTop → Predicts (↑V) (cubesAt G T) f B

lemma ordered_small (v : ∀ j, Tendsto (fun i => B (G i).a j) φ (𝓝 0)) (j : Fin m) :
    Tendsto (fun i => ordered (B (G i).a) j) φ (𝓝 0) := by
  apply tendsto_def.mpr
  intro s t
  have h : ∀ᶠ i in φ, ∀ j, B (G i).a j ∈ s := eventually_all.mpr fun j => v j t
  exact h.mono fun _ b => b _

lemma Parameters.flat_small (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (j : Fin d) :
    Tendsto (fun i => P.flat (G i).a j) φ (𝓝 0) :=
  ordered_small (B:=P.raw) (G:=G) (fun j => P.small (P.labels j).1 (P.labels j).2 v) j

theorem Parameters.flat_candidate (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    Candidate φ G (bulkWeight l) P.flat :=
  ⟨fun _ => ordered_mono _,P.nn,P.flat_small v,
    fun _ e _ t => P.predicts (cube_scale (v.mono_left e) t)⟩

lemma Candidate.sorted (p : Candidate φ G f B) (w : Mesh 1) :
    Sorted (damp (B w.a) (size w)) := damp_sorted (p.mono _) (p.nn _) (size_pos _).le

#print axioms ordered_small
#print axioms Parameters.flat_small
#print axioms Parameters.flat_candidate
#print axioms Candidate.sorted

end YMCS.Marked.Corner.Clover.Rate
