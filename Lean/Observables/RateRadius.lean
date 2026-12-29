import RateTrace

/-!
# Round a target inverse rate to a physical lattice cube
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

def radius (x : ℝ) := (x⁻¹) ^ ((1:ℝ)/3)

lemma radius_pos (q : 0 < x) : 0 < radius x := Real.rpow_pos_of_pos (inv_pos.mpr q) _

lemma radius_cube (q : 0 < x) : radius x ^ 3 = x⁻¹ := by
  rw [radius,← Real.rpow_mul_natCast (inv_nonneg.mpr q.le)]
  norm_num

lemma radius_large (s : Tendsto u φ (𝓝 0)) (q : ∀ᶠ i in φ, 0 < u i) :
    Tendsto (fun i => radius (u i)) φ atTop := by
  have v : Tendsto u φ (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨s,q⟩
  have a := tendsto_inv_nhdsGT_zero.comp v
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [a.eventually (eventually_ge_atTop (x^3)),q] with i e b
  by_contra! y
  have h := pow_lt_pow_left₀ y (radius_pos b).le (by decide : (3:ℕ) ≠ 0)
  rw [radius_cube b] at h
  exact h.not_ge e

def steps (w : Mesh 1) (x : ℝ) := ⌈x/(2*w.a)⌉₊

lemma steps_le (w : Mesh 1) (x : ℝ) : x ≤ 2*(w.a * steps w x) := by
  rw [← mul_assoc,mul_comm]
  exact (div_le_iff₀ (by have := w.pos;positivity)).mp (Nat.le_ceil _)

lemma steps_ge (w : Mesh 1) (q : 0 < x) : 2*(w.a * steps w x) ≤ x + 2*w.a := by
  have b := w.pos
  have p := Nat.ceil_lt_add_one (by positivity : 0 ≤ x/(2*w.a))
  have e := (mul_lt_mul_of_pos_right p (by positivity : 0 < 2*w.a))
  rw [add_mul,div_mul_cancel₀ _ (by positivity : 2*w.a ≠ 0),one_mul] at e
  rw [← mul_assoc,mul_comm]
  exact e.le

#print axioms radius_pos
#print axioms radius_cube
#print axioms radius_large
#print axioms steps_le
#print axioms steps_ge

end YMCS.Marked.Corner.Clover.Rate
