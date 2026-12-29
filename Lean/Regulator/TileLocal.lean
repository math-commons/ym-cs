import TileFace
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}
open Schur.Estimate YMCS.TreeQuotient.Wave
variable {G : Field (fine k M)} {e : Site M × Axis} {w : Seeds k}
variable {U : Field M}


def nearLinks (U : Field M) (x : Site M) (r : ℝ) :=
  ∀ p : List Dir, p.length < 2 → ∀ i, op.d (U ((Torus.links U).endAt x p,i)) 1 ≤ r

theorem local_residual (h : ∀ e, op.d (G e) 1 ≤ a) (p : 0 ≤ a)
    (y : ∀ e, op.d (U e) 1 ≤ a) (f : ample k a ≤ 1/2)
    (u : 0 ≤ r) (q : Torus.near G (start k x) (17*k.val+2) r)
    (v : nearLinks (mismatch U G) x r) (i c : Axis) :
    |residual U G i c x| ≤ 83*ample k a*(spread k*r) := by
  have z (j : Axis) : EdgeControl U G (x,j) c (ample k a) (spread k*r) := by
    have g₀ : 16*k.val+2 ≤ 17*k.val+2 := by omega
    refine edge_control (e := (x,j)) h p y f u (fun b hb => q b (hb.trans_le g₀)) ?_ c
    simpa only [Links.endAt,List.map_nil,List.sum_nil,add_zero] using v [] (by decide) j
  have w (i j : Axis) :
      EdgeControl U G (step x i,j) c (ample k a) (spread k*r) := by
    refine edge_control (e := (step x i,j)) h p y f u ?_ ?_ c
    · have k₀ := reach_near (segment i k.val) q (m := 16*k.val+2)
        (by simp only [YMCS.TreeQuotient.segment,List.length_replicate]; omega)
      rw [segment_end] at k₀
      exact k₀
    · have g := v [(i,false)] (by simp) j
      rw [Links.start,Links.endAt,List.map_nil,List.sum_nil,add_zero] at g
      exact g
  refine face_residual (z (i+1)) (w (i+1) (i+2)) (w (i+2) (i+1)) (z (i+2))
    (f := tileSample G x (i+1) (i+2) c) ?_
  intro j
  refine (translated_error h p q _ _ _ j).trans ?_
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right (spread_large k) u) (by positivity) ?_
  · unfold ample
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k.val) p]
  · unfold ample
    positivity

end
end YMCS.Torus.Squares
