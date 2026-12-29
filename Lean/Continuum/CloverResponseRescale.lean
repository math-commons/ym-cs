import CloverResponseRegular
/-! Rescale a box and its old reference cube at a common new spacing, with the same auxiliary reference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1} {d : ι → ℝ}

def factor (t : ℝ) := if 0 < t then t⁻¹ else 1

lemma factor_pos (t : ℝ) : 0 < factor t := by
  unfold factor
  split <;> positivity

def roundAt (r : Mesh 1) (t : ℝ) : Rounding 1 (r.a * factor t) :=
  pick one_pos (mul_pos r.pos (factor_pos t))

def mainBox (r : Mesh 1) (t : ℝ) : Mesh 1 :=
  let a := roundAt r t
  ⟨a.a,a.positive,r.sides,r.counts,a.m,a.hm,a.near⟩

def oldBox (r : Mesh 1) (t : ℝ) : Mesh 1 :=
  let a := roundAt r t
  ⟨a.a,a.positive,cube r.ref,fun _ => r.ref_count,a.m,a.hm,a.near⟩

lemma ratio_rescale (r : Mesh 1) (t : ℝ) :
    volumeRatio (mainBox r t) = volumeRatio r * volumeRatio (oldBox r t) := by
  apply mul_right_cancel₀ (show (Fintype.card (Site (cube (roundAt r t).m)):ℝ) ≠ 0 from
    by positivity)
  rw [mul_assoc]
  have e := cube_vol (mainBox r t)
  have f := cube_vol (oldBox r t)
  change volumeRatio (mainBox r t) * Fintype.card (Site (cube (roundAt r t).m)) =
    (Fintype.card (Site r.sides):ℝ) at e
  change volumeRatio (oldBox r t) * Fintype.card (Site (cube (roundAt r t).m)) =
    (Fintype.card (Site (cube r.ref)):ℝ) at f
  rw [e,f,cube_vol]

theorem split_balance (r : Mesh 1) (k : ℤ) (p : 0 < t)
    (q : 2 * (r.a * factor t) ≤ 1) :
    balance r k t =
      balance (mainBox r t) k 1 - volumeRatio r * balance (oldBox r t) k 1 := by
  have e : beta 1 (roundAt r t).a = beta 1 r.a * t := by
    rw [(roundAt r t).exact_small q,factor,if_pos p,beta,beta,mul_one,mul_one]
    have a := r.pos
    field_simp
  rw [balance,balance,balance,ratio_rescale]
  simp only [mainBox,oldBox,e,mul_one]
  ring

end YMCS.Marked.Replicas
end
