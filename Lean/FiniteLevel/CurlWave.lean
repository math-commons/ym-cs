import AxisGate
import SeamFourier
/-!
# Characters and the forward-link Laplacian on a periodic grid
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

def phase (N k : ℕ) := angle N k
def wave (N k n : ℕ) := (angle N ((k:ℤ)*n)).re
def omega (N k : ℕ) := lap ((k:ℝ)/N)
def filterAt (N k : ℕ) := 1 - omega N k/4

lemma phase_re (N k : ℕ) : (phase N k).re = 1 - omega N k/2 := by
  have z : (k:ℂ)/N*(2*π*Complex.I) = ((2*(π*((k:ℝ)/N)):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  simp only [phase,Momentum.angle,Int.cast_natCast,z,Complex.exp_ofReal_mul_I_re,
    Real.cos_two_mul_eq_one_sub,omega,lap]
  ring

lemma phase_sum (N k : ℕ) : phase N k + conj (phase N k) = ((2-omega N k:ℝ):ℂ) := by
  rw [Complex.add_conj,phase_re]
  congr 1
  ring

lemma unit (N k : ℕ) : phase N k * conj (phase N k) = 1 := by
  rw [Complex.mul_conj',phase,Momentum.norm]
  norm_num

lemma wave_zero (N k : ℕ) : wave N k 0 = 1 := by simp [wave,Momentum.angle]

lemma wave_end (p : 0 < N) (k : ℕ) : wave N k N = 1 := by
  rw [wave,(Momentum.primitive p _).mpr (dvd_mul_left _ _),Complex.one_re]

lemma wave_total (p : 0 < N) (n : ℕ) :
    ∑ k ∈ range N, wave N k n = if N ∣ n then (N:ℝ) else 0 := by
  have e := Momentum.sum_angle p (n:ℤ)
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => angle N (k*(n:ℤ)))] at e
  simp only [Int.natCast_dvd_natCast] at e
  simp only [wave,← Complex.re_sum,e]
  split <;> simp

lemma wave_vanish (t : 0 < n) (q : n < N) : ∑ k ∈ range N, wave N k n = 0 := by
  rw [wave_total (t.trans q),if_neg (Nat.not_dvd_of_pos_of_lt t q)]

lemma omega_nn (N k : ℕ) : 0 ≤ omega N k := lap_nn _

lemma omega_zero (N : ℕ) : omega N 0 = 0 := by simp [omega,lap]

lemma omega_pos (t : 0 < n) (q : n < N) : 0 < omega N n := by
  by_contra! h
  have v := le_antisymm h (omega_nn N n)
  have z : phase N n = 1 := by
    have s := phase_sum N n
    rw [v,sub_zero,Complex.ofReal_ofNat] at s
    have f : (phase N n - 1) * (conj (phase N n) - 1) = 0 := by
      linear_combination unit N n - s
    rcases mul_eq_zero.mp f with g|g
    · exact sub_eq_zero.mp g
    simpa using congrArg (starRingEnd ℂ) (sub_eq_zero.mp g)
  have w := (Momentum.primitive (t.trans q) (n:ℤ)).mp z
  exact Nat.not_dvd_of_pos_of_lt t q (Int.natCast_dvd_natCast.mp w)

#print axioms phase_re
#print axioms phase_sum
#print axioms unit
#print axioms wave_zero
#print axioms wave_end
#print axioms wave_total
#print axioms wave_vanish
#print axioms omega_zero
#print axioms omega_pos

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
