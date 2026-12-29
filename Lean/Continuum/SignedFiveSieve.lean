import SignedFiveRecursion
/-! A finite inclusion-exclusion polynomial with exact values at low failure counts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

def sieve : ℕ → ℝ → ℝ
  | 0, _ => 1
  | d+1, x => sieve d x * (1-((d:ℝ)+1)⁻¹*x)

lemma sieve_zero (d : ℕ) : sieve d 0 = 1 := by
  induction d with
  | zero => rfl
  | succ _ h => simp [sieve,h]

lemma sieve_pos {d r : ℕ} (p : 0 < r) (a : r ≤ d) : sieve d r = 0 := by
  induction d with
  | zero => omega
  | succ d h =>
    by_cases e : r = d+1
    · subst r
      rw [sieve,Nat.cast_add,Nat.cast_one,inv_mul_cancel₀ (by positivity),sub_self,mul_zero]
    rw [sieve,h (by omega),zero_mul]

lemma weighted_sieve (d m : ℕ) :
    (fun x => x^m*sieve (d+1) x) =
    fun x => x^m*sieve d x - ((d:ℝ)+1)⁻¹*(x^(m+1)*sieve d x) := by
  funext x
  rw [sieve]
  ring

lemma sieve_int (d m : ℕ) : Readable (fun x => x^m*sieve d x) := by
  induction d generalizing m with
  | zero => simpa only [sieve,mul_one] using readable_pow m
  | succ d h =>
    rw [weighted_sieve]
    exact (h m).reduce (h (m+1)) _

theorem sieve_moment (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) (n d : ℕ)
    (b : 0 < m) : Rapid l τ k L n (fun x => x^m*sieve d x) := by
  induction d generalizing m with
  | zero => simpa only [sieve,mul_one] using signed_moments k h l p n b
  | succ d ih =>
    rw [weighted_sieve]
    exact (ih b).reduce (ih (Nat.succ_pos _)) p (sieve_int _ _) (sieve_int _ _) _

end YMCS.Marked.Shell.LocalPhase
end
