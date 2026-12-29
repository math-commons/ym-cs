import RateChange

/-!
# Recover sector rates up to relative error without knowing any bulk pressure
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

variable {f₁ : Mesh 1 → ℝ} {p₁ : Fin n} {R₁ : Fin n → StateWord}

open Five.Exterior.Counts (excessAt)
open Five.Exterior.Counts.Crossover (ListBound)

lemma change_small (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (w : d * h.S.weight i = (m:ℝ)) (p : Substitute V (measure D i) f)
    (v : Tendsto (fun i => (G i).a) (↑V) (𝓝 0)) (j : Fin m) :
    Tendsto (fun t => coefficient f j (G t).a) (↑V) (𝓝 0) := by
  have y : Tendsto (fun s => (center (G s)).a) (↑V) (𝓝 0) :=
    v.congr fun _ => (anchor_eq _).symm
  exact (((reaches u D i w y).change p).small y j).congr fun _ => (coefficient_eq ..).symm

theorem stable_rate (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (w : d * h.S.weight i = (m:ℝ))
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (p : ∀ V : Ultrafilter α, ↑V ≤ φ → Substitute V (measure D i) f) (j : Fin m) :
    (fun t => coefficient f j (G t).a) ~[φ]
      (fun t => coefficient (measure D i) j (G t).a) := by
  apply relative_of_ultra
  intro V h
  have y := v.mono_left h
  refine Matched.relative (G:=G) ?_ y (change_small u D i w (p V h) y j)
    (coefficient_limit u D i w j y) (fun _ => coefficient_nn _ _ _)
    (fun _ => coefficient_nn _ _ _)
  intro T t
  have g := cube_scale y t
  obtain ⟨_,a₀⟩ := (regular V u D i w).rows g
  have e := (change_limit u D i w (p V h) g a₀ j).sub (entry_limit u D i w g a₀ j)
  rw [sub_self] at e
  exact e

theorem Parameters.raw_rate (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (p : 0 < d) (i : Fin n) (j : Fin (P.copies i)) :
    (fun t => coefficient (measured D i p) j (G t).a) ~[φ]
      (fun t => P.rate i j (G t).a) :=
  stable_rate P.least D i (P.counts i) v
    (fun _ _ _ _ g => measured_limit P.least p D i g) j

theorem Parameters.raw_zero (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (p : 0 < d) :
    ∀ᶠ t in φ, ∀ i (j : Fin (P.copies i)),
      coefficient (measured D i p) j (G t).a = 0 ↔ P.rate i j (G t).a = 0 :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    relative_zeros (P.raw_rate v p i j)

#print axioms change_small
#print axioms stable_rate
#print axioms Parameters.raw_rate
#print axioms Parameters.raw_zero

end YMCS.Marked.Corner.Clover.Rate
