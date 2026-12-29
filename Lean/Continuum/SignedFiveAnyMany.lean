import SignedFiveCertifyAll
/-! Pay the entropy of selecting the set even when the number of failures grows with the cutoff. -/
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


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {η K : ℝ}

lemma cert_price (q : Mesh 1) (a : q.a ≤ 1)
    (v : 2*Forest.count q.sides*q.a^4 ≤ 1) (d m j : ℕ) :
    ((certificates q.sides d).card : ℝ) * (q.a^(j+4))^(d+m) ≤ (q.a^j)^m := by
  have y := q.pos
  have b : Forest.count q.sides*q.a^4 ≤ 1 := by
    have z : 0 ≤ Forest.count q.sides := by unfold Forest.count; positivity
    linarith only [v,mul_nonneg z (pow_nonneg y.le 4)]
  have e := mul_le_mul_of_nonneg_right (cert_count q.sides d)
    (pow_nonneg (pow_nonneg y.le (j+4)) (d+m))
  refine e.trans ?_
  rw [pow_add _ d,← mul_assoc,← mul_pow]
  have f := pow_le_pow_of_le_one y.le a (Nat.le_add_left 4 j)
  have l₀ : Forest.count q.sides * q.a^(j+4) ≤ 1 :=
    (mul_le_mul_of_nonneg_left f (by unfold Forest.count; positivity)).trans b
  exact (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by unfold Forest.count; positivity) l₀)).trans
      (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_of_le_one y.le a (by omega)) _)

lemma cert_size (q : Mesh 1) (e : q.a ≤ η) :
    η/4 * beta 1 q.a ≤ (blocks η q : ℝ) ∧ (blocks η q : ℝ) ≤ η * beta 1 q.a := by
  have a := q.pos
  rw [beta,mul_one,← mul_div_assoc,div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  refine ⟨blocks_lower _ _,?_⟩
  rw [blocks,Nat.cast_add,Nat.cast_one]
  have v := Nat.floor_le (div_nonneg (a.le.trans e) a.le)
  have z : 1 ≤ η/q.a := (one_le_div a).mpr e
  rw [← mul_div_assoc,mul_comm η 4,mul_div_assoc]
  linarith

end YMCS.Marked.Shell.LocalPhase
end
