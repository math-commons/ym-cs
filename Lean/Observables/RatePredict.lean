import RateFlat

/-!
# Identify a sorted relaxation list from its first power sums on each scale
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

variable {B : ℝ → Fin m → ℝ}

def Predicts (φ : Filter α) (G : α → Mesh 1) (f : Mesh 1 → ℝ)
    (B : ℝ → Fin m → ℝ) :=
  ∀ j : Fin m, Tendsto (fun i => f (longer (G i) (Nat.succ_pos j.val)) -
    moments (damp (B (G i).a) (size (G i))) j) φ (𝓝 0)

lemma longer_size (w : Mesh 1) (t : 0 < k) : size (longer w t) = k*size w := by
  have e := (div_eq_iff (volume_pos w).ne').mp (longer_volume w t)
  rw [size,size,e,mul_left_comm]
  rfl

lemma Predicts.extract (u : Predicts φ G f B) (v : Sorted a)
    (b : ∀ i, Sorted (damp (B (G i).a) (size (G i))))
    (t : ∀ j : Fin m, Tendsto (fun i => f (longer (G i) (Nat.succ_pos j.val)))
      φ (𝓝 (moments a j))) :
    Tendsto (fun i => damp (B (G i).a) (size (G i))) φ (𝓝 a) := by
  have c : Tendsto (fun i => moments (damp (B (G i).a) (size (G i)))) φ
      (𝓝 (moments a)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    simpa only [sub_zero,sub_sub_cancel] using (t j).sub (u j)
  have y := ((decode_cont m).tendsto _).comp c
  rw [v.decode] at y
  exact y.congr fun i => (b i).decode

theorem Parameters.predicts (g : Scale φ G L) :
    Predicts φ G (bulkWeight l) P.flat := by
  intro j
  refine (P.partition (g.longer (Nat.succ_pos j.val)).1).congr fun i => ?_
  simp only [moments,damp_nat,← P.flat_sum,longer_size]
  rfl

#print axioms longer_size
#print axioms Predicts.extract
#print axioms Parameters.predicts

end YMCS.Marked.Corner.Clover.Rate
