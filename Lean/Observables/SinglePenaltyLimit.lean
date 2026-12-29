import SinglePenalty

/-!
# Removing the volume choice and passing the three traces to the regulator
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u : ℝ} {w : ℕ → ℝ}

def rawPenalty (g : ℝ) (k : ℤ) (B : ℝ) (o : Mesh S) :=
  (rawMoment g k o 2)⁻¹ + B * (rawMoment g k o 3 / (rawMoment g k o 2)^2 - 1)

lemma penalty_eq (F : Box) (B : ℝ) :
    penalty F B = (probMoment F (2,2) 2)⁻¹ +
      B * (probMoment F (2,2) 3 / (probMoment F (2,2) 2)^2 - 1) := by
  unfold penalty loss probMoment logPower purityInv bend
  norm_num only [Nat.cast_ofNat]
  rw [← exp_neg,sq,← exp_add,← exp_sub]
  congr 2 <;> ring_nf

theorem raw_penalty_limit (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (j : 0 < R) (B : ℝ) :
    Tendsto (rawPenalty g₂ k B) (shapeFilter S R (2,2)) (𝓝 (penalty (box P R) B)) := by
  have h (n : ℕ) (p : 0 < n) := raw_moment_limit (u:=(2,2)) q a j i
    (by norm_num) (by norm_num) p
  have e : probMoment (box P R) (2,2) 2 ≠ 0 := (exp_pos _).ne'
  rw [penalty_eq]
  exact ((h 2 (by decide)).inv₀ e).add
    ((((h 3 (by decide)).div ((h 2 (by decide)).pow 2) (pow_ne_zero 2 e)).sub_const 1).const_mul B)

lemma penalty_shift (F : Box) (z B : ℝ) : penalty (Slab.shifted F z) B = penalty F B := by
  unfold penalty loss purityInv bend Slab.shifted
  ring_nf

theorem penalty_limit (w : Uniform (Stress.rect P) z (log d)) (p : 0 < d) (B : ℝ) :
    Tendsto (fun L => penalty (box P L) B) atTop (𝓝 (d:ℝ)) := by
  rw [show Stress.rect P = box P 1 by funext t x y; simp [box,Stress.rect]] at w
  have g (t : ℝ) (h : 1/2 ≤ t) := large_box w one_pos h (by norm_num : (1:ℝ)/2 ≤ 2)
    (by norm_num : (1:ℝ)/2 ≤ 2)
  have a := g 1 (by norm_num)
  have b := g 2 (by norm_num)
  have c := g 3 (by norm_num)
  have l := (((a.const_mul 2).sub b).rexp).add
    (((((a.add c).sub (b.const_mul 2)).rexp).sub_const 1).const_mul B)
  rw [show 2*log d - log d = log d by ring,show log d + log d - 2*log d = 0 by ring,
    exp_log (by exact_mod_cast p : 0 < (d:ℝ)),exp_zero,sub_self,mul_zero,add_zero] at l
  exact l.congr fun L => penalty_shift (box P L) (-z*(L/1)^3) B

lemma penalty_late (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (h : Stable (Stress.rect P) r) (j : (r:ℝ) < C) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ o in shapeFilter S R (2,2), rawPenalty g₂ k B o < C := by
  obtain ⟨_,d,p,v,w⟩ := h
  have z := (penalty_limit w p B).eventually (gt_mem_nhds
    (lt_of_le_of_lt (Nat.cast_le.mpr v) j))
  filter_upwards [z,eventually_gt_atTop 0] with R b t
  exact (raw_penalty_limit a q i t B).eventually (gt_mem_nhds b)

#print axioms penalty_eq
#print axioms raw_penalty_limit
#print axioms penalty_shift
#print axioms penalty_limit
#print axioms penalty_late

end YMCS.Five.Exterior.OneSquare
