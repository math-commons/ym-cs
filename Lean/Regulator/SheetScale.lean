import SheetRounding
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

lemma input_twice (l : ℕ+) (M : Shape) (n : ℕ) :
    inputGrid l n (twiceTime M) = twiceTime (inputGrid l n M) := by
  funext i
  apply PNat.eq
  rw [input_size]
  fin_cases i <;> simp [twiceTime,input_size,mul_left_comm]

lemma input_sides (l : ℕ+) (M : Shape) (n : ℕ) (F : ℝ) (e : s = (F*l.val^n)⁻¹) :
    sides s (inputGrid l n M) = sides F⁻¹ M := by
  funext j
  rw [sides,input_size,Nat.cast_mul,Nat.cast_pow,sides,e]
  have z : (l.val:ℝ) ≠ 0 := by positivity
  rw [mul_inv_rev]
  field_simp

lemma beta_input (p : 0 < F) (e : s = (F*l.val^n)⁻¹) :
    beta 4 s = F*l.val^n := by
  rw [beta,e]
  field_simp

lemma normalized_sheet (p : 0 < F) (e : s = (F*l.val^n)⁻¹)
    (k : ℤ) (M : Shape) (z : ℝ) :
    actualBill l k F M n =
      2*normalized (beta 4 s) k z (inputGrid l n M) -
        normalized (beta 4 s) k z (inputGrid l n (twiceTime M)) := by
  rw [normalized,normalized,beta_input p e,input_twice,twice_count,actualBill,rawLog,rawLog,
    input_twice]
  ring

end
end YMCS.Torus.ObservationGrid
