import ParityDiffParts
/-!
# Bounds independent of the mesh at fixed geometry

The constants depend only on m. The internal fermion momentum is
still arbitrary.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}
open YMCS.Marked.FiniteLevel.FiveBox
variable (m : ℕ+) {n : ℕ}

def turn (m : ℕ+) := conj (Fourier.phase (8*m.val) 1)

theorem turn_ne : turn m - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have k := congrArg (conj : ℂ → ℂ) h
  rw [turn,starRingEnd_self_apply,map_one,Fourier.phase,Momentum.primitive (by positivity)] at k
  have w : 8 * m.val ∣ 1 := by exact_mod_cast k
  have u : 8 * m.val = 1 := Nat.eq_one_of_dvd_one w
  have p := m.prop
  omega

lemma fixed_rotor (e : L.val = 8*m.val*n) : rotor L n = turn m := by
  have h : 0 < n := by by_contra! a; simp [Nat.eq_zero_of_le_zero a] at e
  rw [rotor,turn,Fourier.phase,← Momentum.multiple,Fourier.phase,Momentum.angle,
    Momentum.angle,e]
  congr 2
  push_cast
  have a : (n:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp

theorem fixed_read (e : L.val = 8*m.val*n) {f : Grid L → ℝ} {C : ℝ} (c : 0 ≤ C)
    (h : ∀ k, |fourth (fun j => f (translate j k))| ≤ C * decay k) :
    ‖read f n‖ ≤ C * (2 * series)^3 / ‖turn m - 1‖^4 := by
  rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr (turn_ne m)) _),mul_comm,← fixed_rotor m e]
  exact by_parts c h n

theorem uniform_residual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (n : ℕ), L.val = 8*m.val*n →
      ∀ p : Grid L, ‖read (residual p) n‖ ≤ C := by
  obtain ⟨C,c,h⟩ := residual_fourth
  refine ⟨C * (2 * series)^3 / ‖turn m - 1‖^4,?_,fun L n e p => fixed_read m e c (h L p)⟩
  have := series_nn
  positivity

theorem uniform_reference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (n : ℕ), L.val = 8*m.val*n →
      ‖read (reference (L:=L)) n‖ ≤ C := by
  obtain ⟨C,c,h⟩ := reference_fourth
  refine ⟨C * (2 * series)^3 / ‖turn m - 1‖^4,?_,fun L n e => fixed_read m e c (h L)⟩
  have := series_nn
  positivity

#print axioms turn_ne
#print axioms fixed_rotor
#print axioms uniform_residual
#print axioms uniform_reference
end YMCS.Curvature.Block.Wilson.Differences
end
