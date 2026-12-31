import ParityDiffGap
/-!
# Scaled link phases near the zero mode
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

lemma phase_mod (L : ℕ+) (n : ℕ) :
    Fourier.phase L (n % L.val) = Fourier.phase L n := by
  have e (r : ℕ) : Fourier.phase L r = Fourier.phase L 1 ^ r := by
    rw [Fourier.phase,Fourier.phase,← Momentum.multiple]
    simp
  rw [e,e n]
  exact mod_pow L.prop 1 n

lemma translate_phase (k : Grid L) (n : ℕ) :
    Fourier.phase L (translate n k).2.2 = Fourier.phase L k.2.2 * Fourier.phase L 1 ^ n := by
  open Fin.NatCast in
    have p : (translate n k).2.2.val = (k.2.2.val+n)%L.val := by
      change (k.2.2.val + n % L.val) % L.val = _
      rw [Nat.add_mod_mod]
  rw [p,phase_mod,Fourier.phase,Nat.cast_add,Momentum.add,Fourier.phase,Fourier.phase,
    ← Momentum.multiple]
  simp

lemma phase_dist (L : ℕ+) (j : ℕ) :
    ‖Fourier.phase L j - 1‖ ^ 2 = omega L j := by
  have a := slope_sq L j
  rw [Complex.mul_conj',Fourier.slope] at a
  exact_mod_cast a

lemma phase_upper (L : ℕ+) (j : ℕ) :
    ‖Fourier.phase L j - 1‖ ≤ 8 * ((j:ℝ)/L) := by
  have a := YMCS.Marked.FiniteLevel.MixedUV.Axial.quadratic (p:= (j:ℝ)/L)
  change omega L j ≤ _ at a
  rw [← phase_dist] at a
  nlinarith [show 0 ≤ (j:ℝ)/L by positivity]

lemma folded_phase (j : Fin L.val) :
    ‖Fourier.phase L j - 1‖ ≤ 8 * ((Shell.radius j:ℝ)/L) := by
  have a := phase_upper L (Shell.radius j)
  have e : ‖Fourier.phase L (Shell.radius j) - 1‖ ^ 2 =
      ‖Fourier.phase L j - 1‖ ^ 2 := by rw [phase_dist,phase_dist,Shell.folded]
  nlinarith [norm_nonneg (Fourier.phase L (Shell.radius j)-1)]

namespace Sample

def freq (a : Axis) (i : Sample) (n : ℕ) :=
  Fourier.phase i.side (pitchOf (i.atZ n) a)

def jump (a : Axis) (i : Sample) :=
  if a = 2 then Fourier.phase i.side 1 else 1

theorem freq_step (a : Axis) (i : Sample) (n : ℕ) :
    freq a i (n+1) = freq a i n * jump a i := by
  fin_cases a
  · simp [freq,jump,atZ,translate,pitchOf,pitch]
  · simp [freq,jump,atZ,translate,pitchOf,pitch]
  · change Fourier.phase i.side (translate (n+1) i.k).2.2 =
      Fourier.phase i.side (translate n i.k).2.2 * jump 2 i
    rw [translate_phase,translate_phase,pow_succ,← mul_assoc,jump,if_pos rfl]

lemma jump_bound (a : Axis) (i : Sample) :
    ‖(i.size:ℂ) * (jump a i - 1)‖ ≤ 8 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos i.size_pos]
  unfold jump
  split
  · have h := phase_upper i.side 1
    rw [Nat.cast_one,← mul_div_assoc,mul_one,le_div_iff₀ (show (0:ℝ) < i.side from i.size_pos)] at h
    rw [mul_comm]
    exact h
  norm_num

lemma freq_near (a : Axis) (i : Sample) (n : ℕ) :
    ‖freq a i n - 1‖ ≤ 8 * ((n:ℝ)+1) * i.scale := by
  have h : ‖freq a i n - 1‖ ≤ 8 * ((extent (i.atZ n):ℝ)/i.size) := by
    have b (j : Fin i.side.val) (e : Shell.radius j ≤ extent (i.atZ n)) :
        ‖Fourier.phase i.side j - 1‖ ≤ 8 * ((extent (i.atZ n):ℝ)/i.size) := by
      apply (folded_phase (L:=i.side) j).trans
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast e)
        i.size_pos.le) (by norm_num)
    fin_cases a
    · exact b (i.atZ n).1 (by unfold extent; omega)
    · exact b (i.atZ n).2.1 (by unfold extent; omega)
    · exact b (i.atZ n).2.2 (by unfold extent; omega)
  refine h.trans ?_
  rw [scale,mul_assoc,← mul_div_assoc ((n:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (i.atZ_le n)
    i.size_pos.le) (by norm_num)

end Sample
#print axioms translate_phase
#print axioms Sample.freq_step
#print axioms Sample.jump_bound
#print axioms Sample.freq_near
end YMCS.Curvature.Block.Wilson.Differences
end
