import RatePredict

/-!
# The first transfer eigenvalue powers follow the ordered volume rates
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

def leading (l : ℕ) (w : Mesh 1) (j : ℕ) :=
  level l w (number w 2) (number w 0) (number w 1) j

lemma leading_sorted (l d : ℕ) (w : Mesh 1) :
    Sorted (fun j : Fin d => leading l w j) := by
  have v := Five.Exterior.Counts.valid
    (Stress.bare_valid l (number w 0) (number w 1)
      (by have := w.pos; unfold beta; positivity : 0 ≤ beta 1 w.a)) (w.counts 2)
  exact ⟨fun _ _ p => v.order p,fun j =>
    ⟨v.nn _,(v.order (Nat.zero_le _)).trans_eq v.first⟩⟩

lemma family_sorted (g : Family V G l L d σ A₀) :
    Sorted (fun j => (A₀ j:ℝ)) :=
  ⟨fun i j p => le_of_tendsto_of_tendsto (g.tracks j) (g.tracks i)
    (.of_forall fun t => (leading_sorted l d (G t)).down p),
    fun i => ⟨(A₀ i).prop,NNReal.coe_le_coe.mpr (g.list.1 i)⟩⟩

lemma family_damp (g : Family V G l L d σ A₀) :
    Tendsto (fun i => damp (P.flat (G i).a) (size (G i))) (↑V)
      (𝓝 (fun j => (A₀ j:ℝ))) := by
  apply (P.predicts g.scale).extract (family_sorted g)
    (fun i => damp_sorted (ordered_mono _) (P.nn _) (size_pos _).le)
  intro j
  simpa only [curve,Real.rpow_natCast,moments] using
    (g.limits _ _ (g.scale.longer (Nat.succ_pos j.val))).2

theorem Parameters.spectrum (g : Scale φ G L) (j : Fin d) :
    Tendsto (fun i => leading l (G i) j - damp (P.flat (G i).a) (size (G i)) j)
      φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨_,y⟩ := P.least.domain
  obtain ⟨_,c⟩ := Family.build (g.refine v) y
  simpa only [sub_self,leading,Five.Exterior.Counts.Crossover.count] using (c.tracks j).sub (tendsto_pi_nhds.mp (family_damp P c) j)

#print axioms leading_sorted
#print axioms family_sorted
#print axioms family_damp
#print axioms Parameters.spectrum

end YMCS.Marked.Corner.Clover.Rate
