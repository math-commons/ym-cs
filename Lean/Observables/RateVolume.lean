import RateHalf

/-!
# Physical inverse volumes chosen from the half-height crossings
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

open Torus.Bridge.Chart (dim)
variable {w : Mesh 1}

def size (w : Mesh 1) := w.a^3 * volumeAt w

lemma size_pos (w : Mesh 1) : 0 < size w := mul_pos (pow_pos w.pos _) (volume_pos w)

def decay (f : Mesh 1 → ℝ) (j : Fin m) (w : Mesh 1) :=
  if BddAbove (above f j w) then Real.log 2 / size (cubeAt w (lastAt f j w)) else 0

def term (f : Mesh 1 → ℝ) (j : Fin m) (w : Mesh 1) :=
  Real.exp (-(decay f j w * size w))

lemma decay_nn (f : Mesh 1 → ℝ) (j : Fin m) (w : Mesh 1) : 0 ≤ decay f j w := by
  unfold decay
  split
  · exact div_nonneg (Real.log_nonneg (by norm_num)) (size_pos _).le
  exact le_rfl

lemma term_eq (u : BddAbove (above f j w)) :
    term f j w = Real.exp (-(Real.log 2 * (volumeAt w / volumeAt (cubeAt w (lastAt f j w))))) := by
  rw [term,decay,if_pos u,size,size]
  have h : (cubeAt w (lastAt f j w)).a = w.a := rfl
  rw [h]
  have a := w.pos
  have b := volume_pos (cubeAt w (lastAt f j w))
  congr 2
  field_simp

lemma cube_diverges (t : Tendsto (fun i => (G i).a * T i) φ atTop) :
    Tendsto (fun i => size (cubeAt (G i) (T i))) φ atTop := by
  have d : Tendsto (fun i => (G i).a * lengthOf (T i)) φ atTop :=
    tendsto_atTop_mono (fun i => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by unfold lengthOf;omega)) (G i).pos.le) t
  refine ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp d).congr fun i => ?_
  simp only [Function.comp_apply,size,cube_volume,mul_pow]
  rfl

theorem Reaches.small (r : Reaches V G f m)
    (v : Tendsto (fun i => (G i).a) (↑V) (𝓝 0)) (j : Fin m) :
    Tendsto (fun i => decay f j (G i)) (↑V) (𝓝 0) := by
  rcases Ultrafilter.eventually_or (f:=V) |>.mp (.of_forall fun i =>
      em (BddAbove (above f j (G i)))) with h|h
  · refine ((cube_diverges (r.late v h)).const_div_atTop (Real.log 2)).congr' ?_
    exact h.mono fun _ u => (if_pos u).symm
  exact tendsto_const_nhds.congr' (h.mono fun _ u => (if_neg u).symm)

#print axioms size_pos
#print axioms decay_nn
#print axioms term_eq
#print axioms cube_diverges
#print axioms Reaches.small

end YMCS.Marked.Corner.Clover.Rate
