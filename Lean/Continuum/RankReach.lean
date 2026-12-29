import RankSequence
/-! One side may start anywhere beyond the truncation threshold. The extrapolation cost is independent of the starting width. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {B : ℝ}

theorem across (hr : 0 < r) (a : 0 < B) (k : 0 < K) (he : 0 ≤ ε)
    (P : ℝ → ℕ → ℝ) (b : ℕ → Fin r → ℝ) (g : ∀ i j, b i j ∈ Set.Icc (0:ℝ) 1)
    (cmp : ∀ x ∈ Set.Icc K (4*K), ∀ i : ℕ, 0 < i → i ≤ r+1 →
      |P x i| ≤ B ∧ |∑ j, b i j ^ x| ≤ B ∧ |P x i - ∑ j, b i j ^ x| ≤ ε)
    (seed : ∀ x ∈ Set.Icc K (2*K), |coefficient (P x) (r+1)| ≤ B^(r+1)*ε)
    (l : 2*K < x) (u : x ≤ 4*K) :
    |coefficient (P x) (r+1)| ≤ grow r B*ε := by
  let Q (s : ℝ) (i : ℕ) := ∑ j, b i j ^ s
  let f := fun s => coefficient (Q s) (r+1)
  have err (s : ℝ) (hs : s ∈ Set.Icc K (4*K)) :
      |coefficient (P s) (r+1) - f s| ≤ (2*B+2)^r * ε :=
    coefficient_error a.le _ (cmp s hs)
  have e (s : ℝ) (hs : s ∈ Set.Icc K (2*K)) :
      |f s| ≤ (B^(r+1)+(2*B+2)^r)*ε := by
    have q := abs_sub_le (f s) (coefficient (P s) (r+1)) 0
    rw [sub_zero,sub_zero,abs_sub_comm (f s)] at q
    linarith only [q,seed s hs,err s ⟨hs.1,by linarith [hs.2]⟩]
  have t (v : ℝ) (hv : 0 < v) :
      expansion (terms r r) (fun j : ℕ => f (K+v*j)) :=
    coefficient_nodes (fun j : ℕ => Q (K+v*j)) fun i _ _ => truncated_nodes b g k hv i
  have z := extend_atoms hr k (by positivity) f t e l u
  have q := abs_sub_le (coefficient (P x) (r+1)) (f x) 0
  rw [sub_zero,sub_zero] at q
  unfold grow
  linarith only [q,z,err x ⟨by linarith,u⟩]

theorem reach (v : Panel) (hk : degree r ≤ K) (hr : 0 < r) (he : 0 ≤ ε) (e : cost r * ε < 1)
    (a : ∀ m : ℕ, 0 < m → m ≤ r+1 → u (thermal (v.D m) 1) (r+1) ≤ ε)
    (h : ∀ s ∈ Set.Icc 1 (2*K), u (thermal (v.A s) 1) (r+1) ≤ ε)
    (hs : s ∈ Set.Icc 1 (4*K)) :
    u (thermal (v.A s) 1) (r+1) ≤ cost r * ε := by
  have d := degree_one r
  have l := le_mul_of_one_le_left he (cost_one r)
  have q := l.trans e.le
  rcases le_or_gt s (2*K) with b|b
  · exact (h s ⟨hs.1,b⟩).trans l
  have y := a 1 one_pos (by omega)
  rw [Nat.cast_one] at y
  refine v.restore (one_pos.trans_le hs.1) he e
    (across hr (one_pos.trans_le d) (one_pos.trans_le (d.trans hk)) he v.val (v.nodes r) (v.nodes_ok r)
      (fun _ t _ u j => v.truncate (hk.trans t.1) u q (a _ u j))
      (fun z hz => v.input_bound (d.trans (hk.trans hz.1)) (y.trans q)
        (h z ⟨d.trans (hk.trans hz.1),hz.2⟩)) b hs.2)

end LimitRank

end Exterior
end YMCS.Five
end
