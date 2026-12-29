import PlateauHigh
/-!
# An exponential error bound in the order of every even difference
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
lemma Band.mono (a : Band f d B δ K) (p : 0 ≤ δ) (q : δ ≤ ε) :
    Band f d B ε K := by
  obtain ⟨X,w,b⟩ := a.heat
  exact ⟨fun t h => (a.flat t h).trans q, X,w,b.mono (pow_le_pow_left₀ p q _)⟩

theorem Band.high_bound (a : Band f d B δ K) (l : 3 ≤ B)
    (e : 0 ≤ δ) (v : δ ≤ 1/128) (m : 1 ≤ t) (u : t ≤ 2*B)
    (p : 0 < h) (q : 1+2*h ≤ B) (i : 0 < k) (j : k ≤ K) :
    |jump h (fun s => exp (f s)) (2*k) t| ≤ (256*δ)^k := by
  obtain ⟨X,w,b⟩ := a.heat
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.ne'
  obtain ⟨s,y,g⟩ := b
  have z := high_sum w p (one_pos.trans_le m) (k+1)
  have c := hasSum_le (a.flat.high_cap w l e v m u p q k) z
    (y.add ((spread_sum w p).mul_left (32*(8*δ)^k)))
  rw [abs_of_nonneg ((high_nn (w.1 0) t h (k+1)).trans
    (le_hasSum z 0 (fun j _ => high_nn (w.1 j) t h (k+1))))]
  exact c.trans ((add_le_add (g.trans (pow_le_pow_of_le_one e (by linarith) j))
    (mul_le_mul_of_nonneg_left (a.flat.spread_total p q) (by positivity))).trans (arithmetic e k))

theorem Flat.begin (a : Flat f d B δ) (w : HeatList f X) (p : 3 ≤ B) (e : 0 ≤ δ) :
    Band f d B (16*δ) 1 :=
  ⟨fun t h => (a t h).trans (by linarith), X,w,by simpa using a.discard w p⟩

#print axioms Band.mono
#print axioms Band.high_bound
#print axioms Flat.begin
end YMCS.Marked.FiniteLevel.Plateau
