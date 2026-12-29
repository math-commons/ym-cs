import TripletScale

/-!
# One modest drop of the local excess certifies both five-box diagnostics
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}

lemma collapse (h : Trace F) (q : 6 ≤ K) (p : 0 < τ)
    (a : start F K ≤ B) (u : 432 * cost F K ≤ τ)
    (v : start F K - diff F K 3 3 3 ≤ τ/2) :
    delta F ≤ τ ∧ logB F ≤ B + τ := by
  constructor
  · linarith only [deficit h q,v,u]
  linarith only [count_bound h q,a,u,v,p]

theorem descent (p : 0 < g) (a : Candidate g k P) (e : 0 < τ) (t : 0 < L)
    (v : 6 * 3^n ≤ K) (u : 432 * 27^n * cost (box P L) K ≤ τ)
    (b : start (box P L) K ≤ B) (c : start (box P L) K < n*τ/2) :
    ∃ R, 0 < R ∧ delta (box P R) ≤ τ ∧ logB (box P R) ≤ B + τ := by
  induction n generalizing L K with
  | zero =>
    norm_num at v c
    exact (c.not_ge (start_nn (unpriced p a t) (by linarith : 1 ≤ K))).elim
  | succ n ih =>
    have h := unpriced p a t
    have y : 6 ≤ K := le_trans (le_mul_of_one_le_right (by norm_num)
      (one_le_pow₀ (by norm_num))) v
    have o : 0 < K := by linarith
    have j : 432 * cost (box P L) K ≤ τ := by
      have d := cost_nn h (show 1 ≤ K by linarith)
      have z : (1:ℝ) ≤ 27^(n+1) := one_le_pow₀ (by norm_num)
      linarith only [u,mul_le_mul_of_nonneg_right z d]
    by_cases w : start (box P L) K - diff (box P L) K 3 3 3 ≤ τ/2
    · exact ⟨L,t,collapse h y e b j w⟩
    have d := lt_of_not_ge w
    refine ih (L:=3*L) (K:=K/3) (by positivity) ?_ ?_ ?_ ?_
    · rw [pow_succ] at v
      linarith only [v]
    · rw [pow_succ] at u
      linarith only [u,mul_le_mul_of_nonneg_left (enlarge h o)
        (show 0 ≤ (27:ℝ)^n by positivity)]
    · rw [fixed_ref _ _ o]
      linarith only [d,b,e]
    rw [fixed_ref _ _ o]
    push_cast at c
    linarith only [c,d]

#print axioms collapse
#print axioms descent

end YMCS.Five.Exterior.Slab.AlongTime.Window
