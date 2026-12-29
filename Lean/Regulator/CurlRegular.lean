import CurlQuotient

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
noncomputable section
open Cells Schur.Window YMCS.FourierMinimum
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {C : Schur.Cov (fine l M)}
variable (x : Site (fine l M)) (i j a : Axis) (p : Mode (fine l M)) (q : Mode M)

def carried (l : ℕ+) (C : Schur.Cov (fine l M)) (x : Site (fine l M)) (i j : Axis)
    (q : Mode M) : ℂ :=
  ∑ p ∈ Cells.fiber l q, p (residuePhase l x) * crossed l M p i j * C p j

def diagonal (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (x : Site (fine l M))
    (i j : Axis) (q : Mode M) : ℂ :=
  if q = 0 then 1 else carried l C x j i q / Schur.step l M τ C q i

def residual (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (x : Site (fine l M))
    (i j : Axis) (q : Mode M) : ℂ :=
  Schur.k q i * (carried l C x i j q - diagonal l τ C x i j q * Schur.step l M τ C q j)

lemma carry_curl (C : Schur.Cov (fine l M)) (τ : ℝ) :
    amplitude l τ C x i j a q =
    Schur.k q i * carried l C x i j q * mat (Schur.step l M τ C) q j a -
    Schur.k q j * carried l C x j i q * mat (Schur.step l M τ C) q i a := by
  simp only [amplitude,carried,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have w := (mem_filter.mp hp).2
  rw [modeRow,wedge,← w]
  linear_combination
    -p (residuePhase l x) * C p j * mat (Schur.step l M τ C) (foldMode l M p) j a * crossed_k i j p
    +p (residuePhase l x) * C p i * mat (Schur.step l M τ C) (foldMode l M p) i a * crossed_k j i p

def regularFaces (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (x : Site (fine l M))
    (i j u v : Axis) (q : Mode M) : ℂ :=
  (if u = i ∧ v = j then diagonal l τ C x i j q else 0) +
  if v = j then residual l τ C x i j q *
    ((FourierMinimum.face (Schur.h (Schur.step l M τ C) q) (Schur.k q) u j:ℂ) *
      conj (Schur.k q u)) else 0

lemma regular_action (C : Schur.Cov (fine l M)) (τ : ℝ) :
    outputAt (regularFaces l τ C x i j) a q =
    diagonal l τ C x i j q * wedge (Schur.k q) (Schur.Window.unit a) i j +
    residual l τ C x i j q * mat (Schur.step l M τ C) q j a := by
  simp only [outputAt,regularFaces,add_mul,sum_add_distrib,ite_mul,zero_mul,ite_and]
  simp [mat,mul_sum,mul_assoc]

/-- An alternative exact extension on faces. Its two scalar amplitudes
are arranged for cancellation at the principal alias. -/
theorem regular_extension (h : Schur.Positive (Schur.step l M τ C)) :
    amplitude l τ C x i j a = outputAt (regularFaces l τ C x i j) a := by
  funext q
  rw [regular_action]
  by_cases e : q = 0
  · simp [e,harmonic,residual,Schur.zero_k,wedge]
  have t : diagonal l τ C x i j q * (Schur.step l M τ C q i:ℂ) = carried l C x j i q := by
    rw [diagonal,if_neg e,div_mul_cancel₀ _ (by exact_mod_cast (h q i).ne')]
  rw [carry_curl,← quotient_curl i j a q _ h,residual]
  linear_combination Schur.k q j * mat (Schur.step l M τ C) q i a * t

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
