import RateRadius

/-!
# Each positive vanishing rate has growing cubes that resolve it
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

def lengthAt (w : Mesh 1) (t : ℕ) := w.a * lengthOf t

lemma lengthAt_cube (w : Mesh 1) (t : ℕ) : size (cubeAt w t) = lengthAt w t ^ 3 := by
  rw [size,cube_volume,lengthAt,mul_pow]
  rfl

lemma rounded (w : Mesh 1) (q : 0 < x) :
    lengthAt w (steps w x) ∈ Set.Icc x (x+4*w.a) := by
  have a := w.pos
  have v := steps_le w x
  have e := steps_ge w q
  unfold lengthAt lengthOf
  push_cast
  constructor <;> linarith

lemma round_limit (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (t : Tendsto u φ atTop) :
    Tendsto (fun i => lengthAt (G i) (steps (G i) (u i)) / u i) φ (𝓝 1) := by
  have e := ((v.const_mul 4).div_atTop t).const_add 1
  rw [add_zero] at e
  have d := t.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (d.mono fun i b => (one_le_div b).mpr (rounded (G i) b).1) ?_
  filter_upwards [d] with i b
  have r := div_le_div_of_nonneg_right (rounded (G i) b).2 b.le
  rwa [add_div,div_self b.ne'] at r

theorem target_cube (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (s : Tendsto u φ (𝓝 0)) (q : ∀ᶠ i in φ, 0 < u i) :
    ∃ T : α → ℕ, Tendsto (fun i => (G i).a * T i) φ atTop ∧
      Tendsto (fun i => u i * size (cubeAt (G i) (T i))) φ (𝓝 1) := by
  let t := fun i => radius (u i)
  have y := radius_large s q
  refine ⟨fun i => steps (G i) (t i),tendsto_atTop_mono (fun i => ?_)
    (y.atTop_mul_const (by norm_num : (0:ℝ) < 1/2)),?_⟩
  · change t i * (1/2) ≤ _
    linarith only [steps_le (G i) (t i)]
  have b := (round_limit v y).pow 3
  rw [one_pow] at b
  refine b.congr' ?_
  filter_upwards [q] with i a
  rw [div_pow,radius_cube a,div_inv_eq_mul,lengthAt_cube,mul_comm]

#print axioms lengthAt_cube
#print axioms rounded
#print axioms round_limit
#print axioms target_cube

end YMCS.Marked.Corner.Clover.Rate
