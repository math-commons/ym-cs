import LadderPropagate
import MeshChord
/-!
# Endpoint maximum and a lower bound backwards along each trace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

lemma one_before (h : Padded Z w) (p : 0 < t) (q : t ≤ L) (k : 1 ≤ Z L) : 1 ≤ Z t := by
  have g := h.2.2 t p
  have u := h.2.2 L (p.trans_le q)
  rcases le_total 1 (w 0) with y|y
  · refine (one_le_pow₀ y).trans ((g.summable.le_tsum 0 (fun i _ => pow_nonneg (h.1 i) _)).trans_eq
      g.tsum_eq)
  exact k.trans (hasSum_le (fun i =>
    pow_le_pow_of_le_one (h.1 i) ((h.2.1 (Nat.zero_le i)).trans y) q) u g)

lemma term_mid (h : 0 ≤ z) (g : a+a = b+c) : 2*z^a ≤ z^b + z^c := by
  have e : z^a*z^a = z^b*z^c := by rw [← pow_add,← pow_add,g]
  have p := pow_nonneg h b
  have q := pow_nonneg h c
  nlinarith only [e,sq_nonneg (z^b-z^c),add_nonneg p q]

lemma trace_mid (h : Padded Z w) : ConvexMesh.Mid (fun i => Z (i+1)) := by
  intro b a c s
  exact hasSum_le (fun i => term_mid (h.1 i) (by omega : a+1+(a+1) = b+1+(c+1)))
    ((h.2.2 (a+1) (by omega)).mul_left 2)
    ((h.2.2 (b+1) (by omega)).add (h.2.2 (c+1) (by omega)))

lemma between (h : Padded Z w) (p : 0 < t) (q : t ≤ L) (u : Z 1 ≤ C)
    (v : Z L ≤ C) : Z t ≤ C := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (p.trans_le q).ne'
  exact (trace_mid h).ceiling u v (Nat.le_of_succ_le_succ q)

#print axioms one_before
#print axioms trace_mid
#print axioms between
end YMCS.Marked.FiniteLevel.Corner
