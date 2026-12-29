import RateCandidates

/-!
# Relative uniqueness from fixed integer time stretches of growing cubes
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

def Resolves (φ : Filter α) (G : α → Mesh 1) (f : Mesh 1 → ℝ) (B : ℝ → Fin m → ℝ) :=
  ∀ V : Ultrafilter α, ↑V ≤ φ → ∀ T : α → ℕ,
    Tendsto (fun i => (G i).a * T i) (↑V) atTop →
    ∃ a : Fin m → ℝ, Sorted a ∧
      (∀ j : Fin m, Tendsto (fun i =>
        f (longer (cubeAt (G i) (T i)) (Nat.succ_pos j.val)))
          (↑V) (𝓝 (moments a j))) ∧
      Tendsto (fun i => damp (B (G i).a) (size (cubeAt (G i) (T i)))) (↑V) (𝓝 a)

theorem Candidate.identify (p : Candidate φ G f C)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (b : Resolves φ G f B)
    (s : ∀ j, Tendsto (fun i => B (G i).a j) φ (𝓝 0)) (e : ∀ a j, 0 ≤ B a j)
    (j : Fin m) :
    (fun i => C (G i).a j) ~[φ] (fun i => B (G i).a j) := by
  apply relative_of_ultra
  intro V h
  refine Matched.relative (G:=G) ?_ (v.mono_left h) ((p.small j).mono_left h)
    ((s j).mono_left h) (fun _ => p.nn _ _) (fun _ => e _ _)
  intro T t
  obtain ⟨a,q,y,c⟩ := b V h T t
  have x := (p.match_cubes V h T t).extract q (fun i => p.sorted _) y
  have u := (tendsto_pi_nhds.mp x j).sub (tendsto_pi_nhds.mp c j)
  rw [sub_self] at u
  exact u

lemma Parameters.resolves (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    Resolves φ G (bulkWeight l) P.flat := by
  intro V h T t
  have g := cube_scale (v.mono_left h) t
  obtain ⟨_,u⟩ := P.least.domain
  obtain ⟨_,a⟩ := Family.build g u
  refine ⟨_,family_sorted a,fun j => ?_,family_damp P a⟩
  simpa only [curve,Real.rpow_natCast,moments,cubesAt] using
    (a.limits _ _ (g.longer (Nat.succ_pos j.val))).2

theorem Parameters.unique (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    {B₀ : ℝ → Fin d → ℝ} (p : Candidate φ G (bulkWeight l) B₀) (j : Fin d) :
    (fun i => B₀ (G i).a j) ~[φ] (fun i => P.flat (G i).a j) :=
  p.identify v (P.resolves v) (P.flat_small v) P.nn j

#print axioms Candidate.identify
#print axioms Parameters.resolves
#print axioms Parameters.unique

end YMCS.Marked.Corner.Clover.Rate
