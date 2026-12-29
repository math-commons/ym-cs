import SpanStatistics
/-!
# A fine enough mesh and a first-power precision requirement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

def mesh (r L : ℕ) := 4*(mass L * ((r:ℝ)+1))*(8*((r:ℝ)+1))

lemma enough (B : Schedule) (r : ℕ) (z : 3 ≤ L) :
    ∀ᶠ j in atTop, mesh r L ≤ (steps B j L:ℝ) := by
  have a : Tendsto B.count atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (two_pos.trans_le B.many))
      (tendsto_pow_atTop_atTop_of_one_lt B.grows)
  have d : Tendsto (fun j => steps B j L) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by omega : 0 < L-1)) a
  exact (tendsto_natCast_atTop_atTop.comp d).eventually (eventually_ge_atTop _)

lemma Counts.binds (h : Counts L C ε p q z) (k : 3 ≤ L)
    (h₀ : exp C ≤ (r:ℝ)+1/8) (e : 0 ≤ ε) (s : 512*(3*ε)*(8*((r:ℝ)+1)) ≤ 1)
    (a : Rounds p q N (3*ε)) (b : Rounds q z N (3*ε)) (u : 0 < N)
    (j : mesh r L ≤ N) :
    |p-q| ≤ 300*ε ∧ |q-z| ≤ 300*ε := by
  have t : 1 ≤ 8*((r:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have f : 512*(3*ε) ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) t).trans s
  have i {x : ℝ} (v : x ≤ C+ε) : 4*exp x ≤ 8*((r:ℝ)+1) := by
    have g := increase (by linarith only [f,v] : x ≤ C+1/2)
    linarith only [g,h₀]
  have ss : 4*exp p ≤ 8*((r:ℝ)+1) ∨ 4*exp q ≤ 8*((r:ℝ)+1) ∨ 4*exp z ≤ 8*((r:ℝ)+1) := by
    rcases h.some with g|g|g
    · exact .inl (i g)
    · exact .inr (.inl (i g))
    exact .inr (.inr (i g))
  have m : mass L * (C+ε) ≤ mass L * ((r:ℝ)+1) :=
    mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp C,h₀,f]) (by unfold mass; positivity)
  obtain ⟨p₁,q₁,z₁⟩ := h.all k
  have fits {x : ℝ} (a : |x| ≤ mass L * (C+ε)) :
      4*|x| * (8*((r:ℝ)+1)) ≤ N := by
    apply le_trans _ j
    unfold mesh
    have := a.trans m
    gcongr
  have j₁ := fits (abs_le.mpr
    ⟨by linarith only [p₁,h.q_nn], by linarith only [q₁,h.p_nn]⟩ : |q-p| ≤ _)
  have j₂ := fits (abs_le.mpr
    ⟨by linarith only [q₁,h.z_nn], by linarith only [z₁,h.q_nn]⟩ : |z-q| ≤ _)
  simpa only [← mul_assoc,show (100:ℝ)*3 = 300 by norm_num] using
    chain a b ss u (by positivity) s t j₁ j₂

#print axioms enough
#print axioms Counts.binds

end YMCS.Marked.FiniteLevel.WindowTest
