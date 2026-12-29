import LevelObservation
/-!
# Using one real return chain for signed observations and terminal shape control
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}


variable {G : Logs} {a : ℂ} {ρ : ℝ}

structure Run (B : Schedule) (k j : ℕ) (s : Shape3) (G : Logs) (a : ℂ) (ρ : ℝ) where
  chain : Data
  delay : ℕ
  C : ℝ
  rate : ℕ → ℝ
  large : ℕ → ℝ → ℝ
  radius : ℝ
  high : ℝ
  peak : ℝ
  p : Head G k a s
  route : Contour.Route chain j delay C rate large radius high peak
  fine : genuine B k j s = chain.original
  cap : chain.Z j = Complex.exp ((vol s:ℂ)*a) * (p.reg + p.pin + p.rest)
  mass : chain.T j ≤ exp (2*C*rate j + vol s * a.re)
  speed : ∀ i, i ≤ j → C*rate i = (B.ell:ℝ)^(j-i)*ρ

variable (r : Run B k j s G a ρ)

include r in
theorem Run.reading (v : 9 * log (k:ℝ) ≤ ρ) : Reading B k j s G a := by
  refine .actual (c:=1) r.p r.route ?_ ?_ ?_ ?_
  · rw [one_mul,r.fine]
  · rw [one_mul,r.cap]
  · rw [norm_one,one_mul];exact r.mass
  rw [r.speed _ le_rfl,Nat.sub_self,pow_zero,one_mul]
  exact v

theorem Run.witness (i : 2 ≤ k) : Thermal.Witness r.chain j r.rate r.C := by
  have t : (1:ℂ)*r.chain.Z j =
      Complex.exp ((vol s:ℂ)*a) * (r.p.reg + r.p.pin + r.p.rest) := by rw [one_mul,r.cap]
  obtain ⟨nz,y⟩ := returned i r.p one_ne_zero t
  exact ⟨r.route.chain,absorb i r.p one_ne_zero nz y (by rw [norm_one,one_mul];exact r.mass),nz⟩

theorem Run.step (p : 32 ≤ B.ell) {i : ℕ} (q : i+1 ≤ j) :
    32*r.rate (i+1) ≤ r.rate i := by
  have v := r.route.one
  have b := r.route.large (i+1) q
  have c : 0 < r.C := by linarith only [v]
  have d : 0 ≤ r.C*r.rate (i+1) := mul_nonneg c.le (by linarith only [b])
  apply le_of_mul_le_mul_left _ c
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_right (show (32:ℝ) ≤ B.ell by exact_mod_cast p) d).trans_eq ?_
  rw [r.speed _ q,r.speed i (by omega),show j-i=j-(i+1)+1 by omega,pow_succ',mul_assoc]

#print axioms Run.reading
#print axioms Run.witness
#print axioms Run.step

end YMCS.Level
