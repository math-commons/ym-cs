import CircuitSigned

/-!
# Factoring the two-limb weights at equidistant displacements
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

open Torus Torus.Rigid Torus.Bridge Chart
open WilsonSlice TimeCycle Plane Strip
open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
open Freeze
open Dominance (markMass markMass_nn)
variable {l : ℕ} {Y : ℕ → Cutoff.Panel}
variable {W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}
variable {L : Fin m → Input → ℂ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι}

variable {X : ι → ℕ → ℝ} {A : Fin d → ℝ} {J R : ι → ℕ}
variable {F : ι → ℕ → ℕ → ℝ} {B : ℝ}

def extra (N J j : ℕ) := 2*(N-j)*J
def offset (R J j : ℕ) := R+j*J

def enclosed (v : PairIndex d → ℝ) (u : ℕ → ℝ) (N R J : ℕ) (k : PairIndex d) :=
  v k * u k.1 ^ (N*J+R) * u k.2 ^ R

def quotient (A : Fin d → ℝ) (k : PairIndex d) := A k.2 / A k.1

lemma factored (v : PairIndex d → ℝ) (u : ℕ → ℝ) (N R J j : ℕ) (p : j ≤ N) :
    part v u (extra N J j + offset R J j) (offset R J j) =
      ∑ k, enclosed v u N R J k * (u k.1 ^ J) ^ (N-j) * (u k.2 ^ J) ^ j := by
  have y : extra N J j + offset R J j = N*J+R+J*(N-j) := by
    unfold extra offset
    rw [mul_assoc,show J*(N-j) = (N-j)*J from mul_comm _ _]
    have h : (N-j)*J + j*J = N*J := by rw [← add_mul,Nat.sub_add_cancel p]
    omega
  refine sum_congr rfl fun k _ => ?_
  rw [y,show offset R J j = R+J*j by rw [offset,mul_comm j],enclosed,pow_add,pow_add,
    pow_mul,pow_mul]
  ring

lemma enclosed_range {v : PairIndex d → ℝ} (e : ∀ i, v i ∈ Set.Icc (0:ℝ) B)
    (p : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (N R J : ℕ) (k : PairIndex d) :
    enclosed v u N R J k ∈ Set.Icc (0:ℝ) B := by
  have y := mul_nonneg (e k).1 (pow_nonneg (p k.1).1 (N*J+R))
  exact ⟨mul_nonneg y (pow_nonneg (p k.2).1 _),
    (mul_le_of_le_one_right y (pow_le_one₀ (p k.2).1 (p k.2).2)).trans
      ((mul_le_of_le_one_right (e k).1 (pow_le_one₀ (p k.1).1 (p k.1).2)).trans (e k).2)⟩

lemma ratio_factor (a b c : ℝ) (p : j < N) :
    c * a ^ (N-j) * b^j = (c*a^N) * (b/a)^j := by
  by_cases y : a = 0
  · rw [y,zero_pow (by omega : N-j ≠ 0),zero_pow (by omega : N ≠ 0)]
    ring
  rw [div_pow,show a^N = a^(N-j)*a^j by rw [← pow_add,Nat.sub_add_cancel p.le]]
  field_simp

#print axioms factored
#print axioms enclosed_range
#print axioms ratio_factor

end YMCS.Marked.Corner.Circuit
