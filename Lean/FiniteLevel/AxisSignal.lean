import AxisTrials
/-!
# A positive lower bound and absolute cluster error suffice without a limiting coefficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
variable {I : Type} [Fintype I]
variable {l r n : ℕ} {c : Free.Span} {d u v : ℝ}

open LocalPair
variable {α : Type} {U : Filter α} {D : α → ℝ}

lemma absolute_slack {s : ℝ} (h : 0 < u) (a : u ≤ v) (p : 0 < s)
    {x y : ℂ} (b : ‖x-y^8‖ < ((1+s)^8-1)*u^8) (c : ‖y‖ = v) :
    ‖x‖ < ((1+s)*v)^8 := by
  have r : 0 < (1+s)^8-1 :=
    sub_pos.mpr (one_lt_pow₀ (by linarith) (by decide))
  have m := b.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le a 8) r.le)
  have k := norm_sub_norm_le x (y^8)
  rw [norm_pow,c] at k
  rw [mul_pow]
  linarith only [k,m]

theorem lower_signal [U.NeBot] (a : 0 < u) (d : Tendsto D U (𝓝 0))
    (p : ∀ᶠ x in U, 0 < D x)
    (g : ∀ᶠ x in U, u ≤ ‖(D x:ℂ)^6 * two l c (D x)‖)
    (q : Clusters U l c D) : signal l c 2 := by
  apply LocalPair.signal_iff.mpr
  intro n
  have t := LocalPair.slack_pos n
  have f : 0 < ((1+LocalPair.slack n)^8-1)*u^8 :=
    mul_pos (sub_pos.mpr (one_lt_pow₀ (by linarith) (by decide))) (by positivity)
  have h := (d.pow 6).mul_const (n:ℝ)
  rw [zero_pow (by decide : (6:ℕ) ≠ 0),zero_mul] at h
  have err := q.norm
  rw [norm_zero] at err
  obtain ⟨x,o,b,j,m,r⟩ := (p.and ((d.eventually_lt_const (half_pos c.pos)).and
    (g.and ((h.eventually_lt_const a).and (err.eventually_lt_const f))))).exists
  let w := LocalPair.target l c (pairAt c (D x))
  have z := absolute_slack a j t r rfl
  rw [scaled_two] at j z
  rw [scaled_sixteen] at z
  have big : (n:ℝ) < w := lt_of_mul_lt_mul_left (m.trans_le j) (pow_pos o 6).le
  have good : copies l c (pairAt c (D x)) < ((1+LocalPair.slack n)*w)^8 := by
    apply (mul_lt_mul_iff_right₀ (pow_pos o 48)).mp
    refine z.trans_eq ?_
    unfold w
    ring
  have y := (Nat.cast_nonneg (α:=ℝ) n).trans_lt big
  refine ⟨_,(1+LocalPair.slack n)*w,valid o b,fits o b,?_,?_,?_,good⟩
  · linarith only [big,mul_pos t y]
  · change (1-LocalPair.slack n)*((1+LocalPair.slack n)*w) < w
    linarith only [mul_pos (sq_pos_of_pos t) y]
  · change w < (1+LocalPair.slack n)*w
    linarith only [mul_pos t y]

#print axioms absolute_slack
#print axioms lower_signal

end YMCS.Marked.FiniteLevel.MixedUV
