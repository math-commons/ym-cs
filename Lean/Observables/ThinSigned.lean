import ThinThreshold

/-!
# The two signed readings at a real aspect ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

abbrev meshes (S R t : ℝ) := shapeFilter S (t*R) (2/t,2/t)

def raw (g₂ : ℝ) (k : ℤ) (o : Mesh S) := (rawMoment g₂ k o 2)⁻¹

lemma live (i : 0 < S) (j : 0 < R) (p : 0 < t) : (meshes S R t).NeBot :=
  thermal_samples i _ (cell_live (by positivity) (by dsimp;positivity) (by dsimp;positivity))

lemma reading_eq (P : Period → ℝ) (R : ℝ) (p : 0 < t) :
    reading (box P R) t = purityInv (box P (t*R)) (2/t) (2/t) := by
  simp only [reading,countAt,purityInv,box,one_mul,
    show 2/t*(t*R) = 2*R by field_simp,mul_assoc (2:ℝ) t R]

theorem raw_limit (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (j : 0 < R) (p : 0 < t) :
    Tendsto (raw g₂ k) (meshes S R t) (𝓝 (reading (box P R) t)) := by
  have h := raw_moment_limit (u:=(2/t,2/t)) q a (mul_pos p j) i
    (by dsimp; positivity) (by dsimp; positivity) (by decide : 0 < 2)
  have v := h.inv₀ (show probMoment (box P (t*R)) (2/t,2/t) 2 ≠ 0 from (exp_pos _).ne')
  rw [reading_eq P R p]
  simp only [probMoment,logPower,Nat.cast_ofNat,← exp_neg,neg_sub] at v
  exact v

lemma reading_limit (w : Uniform (Stress.rect P) z (log d)) (o : 0 < d)
    (p : 0 < t) (b : t ≤ 1/2) :
    Tendsto (fun R => reading (box P R) t) atTop (𝓝 (d:ℝ)) := by
  rw [show Stress.rect P = box P 1 by funext t x y; simp [box,Stress.rect]] at w
  have e : 1/2 ≤ 2/t := (le_div_iff₀ p).mpr (by linarith)
  have h := (((large_box w one_pos (by norm_num : (1:ℝ)/2 ≤ 1) e e).const_mul 2).sub
    (large_box w one_pos (by norm_num : (1:ℝ)/2 ≤ 2) e e)).rexp
  rw [show 2*log d - log d = log d by ring,exp_log (by exact_mod_cast o : 0 < (d:ℝ))] at h
  have f : Tendsto (fun R : ℝ => t*R) atTop atTop := tendsto_id.const_mul_atTop p
  refine (h.comp f).congr fun R => ?_
  rw [reading_eq P R p]
  simp only [Function.comp_apply,Slab.shifted,purityInv]
  ring_nf

#print axioms live
#print axioms reading_eq
#print axioms raw_limit
#print axioms reading_limit

end YMCS.Five.Exterior.OneSquare.Thin
