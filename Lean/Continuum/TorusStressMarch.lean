import TorusStressTailSharp
/-! Once the first omitted weight is suppressed, propagate the whole tail from any starting number of layers. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {s K B : ℝ} {S : Spectrum (rect P)} {r : ℕ}

theorem propagate (a : suppressed k d μ q) (p : 2 ≤ m) (n : ℕ) :
    rawTail k q d (m+n) ≤ rawTail k q d m * exp (-μ*(q.a*n)) := by
  have b (j : ℕ) (e : 2 ≤ j) :
      Summable (fun i => unitWeight (direct k q) (i+d) ^ j) :=
    (summable_nat_add_iff d).mpr (normalize_sum (direct_list k q) e).summable
  rw [show -μ*(q.a*n) = (n:ℝ)*(-μ*q.a) by ring,exp_nat_mul]
  refine hasSum_le (fun i => ?_) (b _ (p.trans (Nat.le_add_right _ _))).hasSum
    ((b _ p).hasSum.mul_right _)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (direct_bounds k q _).1
    (direct_tail_le k q d a i) _) (pow_nonneg (direct_bounds k q _).1 _)

def LongTail (k : ℤ) (d : ℕ) (B μ C : ℝ) (q : Mesh 1) :=
  ∀ n : ℕ, 2*B ≤ q.a*n → rawTail k q d n ≤ C * exp (-μ*(q.a*n))

lemma long_of_start (a : suppressed k d μ q) (c : 0 < C) (h : 0 < μ) (v : 2 ≤ m)
    (p : q.a*m ≤ 2*B) (g : rawTail k q d m ≤ C * exp (-(4*μ)*B)) (u : 0 < B) :
    LongTail k d B μ C q := by
  intro n i
  have b : m ≤ n := by exact_mod_cast le_of_mul_le_mul_left (p.trans i) q.pos
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
  refine (propagate a v j).trans
    ((mul_le_mul_of_nonneg_right g (exp_pos _).le).trans ?_)
  rw [mul_assoc,← exp_add,Nat.cast_add,mul_add]
  apply mul_le_mul_of_nonneg_left _ c.le
  rw [exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left p h.le]

end YMCS.Marked.Stress
end
