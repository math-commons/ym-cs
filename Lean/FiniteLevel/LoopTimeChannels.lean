import LoopTimeGap
/-!
# Equivalent spectral, sparse two-point, and propagating-signal tests
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

open Transfer CommonTime

def channel (S : Data) (v : TestWord) (t : ℝ≥0) :=
  (overlap S (witness v) (later t (witness v))).re

def dropAt (S : Data) (v : TestWord) (n : ℕ) := channel S v n - channel S v (n+1:ℕ)

def bendAt (S : Data) (v : TestWord) (n : ℕ) := dropAt S v n - dropAt S v (n+1)

def Signal (S : Data) : Prop := ∃ v : TestWord, 0 < bendAt S v 2

def Decay (S : Data) (μ : ℝ) : Prop :=
  ∀ v : TestWord, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, bendAt S v n ≤ C * Real.exp (-μ)^n

def FirstDecay (S : Data) (μ : ℝ) : Prop :=
  ∀ v : TestWord, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, dropAt S v n ≤ C * Real.exp (-μ)^n

namespace Model
variable [CompleteSpace E] (A : Model S E) {μ : ℝ}

lemma echo_channel (v : TestWord) (t : ℝ≥0) :
    (⟪A.probe v,A.flow.T t (A.probe v)⟫_ℂ).re = channel S v t := by
  rw [probe,A.shift,A.basis.inner]
  rfl

theorem channel_moment (v : TestWord) (t : ℝ≥0) :
    channel S v t = ∫ z : Band, z.val ^ (t:ℝ) ∂distribution A.flow (A.probe v) := by
  rw [Transfer.spectral,A.echo_channel]

lemma step_channel (v : TestWord) (n : ℕ) :
    CommonTime.step A.flow (A.probe v) n = dropAt S v n := by
  rw [gradient,A.echo_channel,A.echo_channel,dropAt]

lemma energy_channel (v : TestWord) (n : ℕ) :
    CommonTime.energy A.flow (A.probe v) n = bendAt S v n := by
  rw [energy_step,A.step_channel,A.step_channel,bendAt]

theorem signal_iff : Active (reduced A.flow) ↔ Signal S := by
  rw [signal _ A.physical_generation (Transfer.injective _ zero_lt_one)]
  simp only [physical_probe,Function.comp_apply,reduced_energy _ _ (by norm_num : 0 < 2),
    A.energy_channel,Signal]

theorem gap_iff_measures (p : 0 < μ) : Gap (reduced A.flow) μ ↔
    ∀ v : TestWord, Below (distribution A.flow (A.probe v)) (Real.exp (-μ)) := by
  rw [gap_reduced,gap_support A.flow A.generated p]

theorem gap_iff_drops (p : 0 < μ) : Gap (reduced A.flow) μ ↔ FirstDecay S μ := by
  constructor
  · intro g v
    have h := bounded_step A.flow ((gap_reduced _).mp g) (A.probe v)
    simp only [A.step_channel] at h
    exact ⟨_,(Eventually.of_forall h).frequently⟩
  intro h
  refine (A.gap_iff_measures p).mpr fun v => cutoff_step _ _ (Real.exp_pos _).le ?_
  simp only [A.step_channel]
  exact h v

theorem gap_iff_sparse (p : 0 < μ) : Gap (reduced A.flow) μ ↔ Decay S μ := by
  constructor
  · intro g v
    obtain ⟨C,h⟩ := (A.gap_iff_drops p).mp g v
    refine ⟨C,h.mono fun n e => ?_⟩
    have z := decrement_nonneg A.flow (A.probe v) (n+1)
    rw [A.step_channel] at z
    exact (sub_le_self _ z).trans e
  intro h
  refine (A.gap_iff_measures p).mpr fun v => cutoff_energy _ _ (Real.exp_pos _).le ?_
  simp only [A.energy_channel]
  exact h v

end Model

#print axioms Model.echo_channel
#print axioms Model.channel_moment
#print axioms Model.step_channel
#print axioms Model.energy_channel
#print axioms Model.signal_iff
#print axioms Model.gap_iff_measures
#print axioms Model.gap_iff_drops
#print axioms Model.gap_iff_sparse

end YMCS.Torus.WilsonLoop.Time
