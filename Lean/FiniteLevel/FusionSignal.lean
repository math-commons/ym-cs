import FusionWick
/-!
# A scaled pair and its eight reflected copies suffice on one cube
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
variable {α : Type} {U : Filter α}
variable {D G O : α → ℝ}

lemma large_pair (a : 0 < u) (d : Tendsto D U (𝓝 0))
    (g : Tendsto (fun x => D x^6 * G x) U (𝓝 u))
    (p : ∀ᶠ x in U, 0 < D x) (n : ℕ) : ∀ᶠ x in U, (n:ℝ) < G x := by
  have h := (d.pow 6).mul_const (n:ℝ)
  rw [zero_pow (by decide : (6:ℕ) ≠ 0),zero_mul] at h
  filter_upwards [h.eventually_lt g a,p] with x y b
  exact lt_of_mul_lt_mul_left y (pow_nonneg b.le 6)

lemma eight_bound (a : 0 < u)
    (g : Tendsto (fun x => D x^6 * G x) U (𝓝 u))
    (q : Tendsto (fun x => D x^48 * O x) U (𝓝 (u^8)))
    (p : ∀ᶠ x in U, 0 < D x) (n : ℕ) :
    ∀ᶠ x in U, O x < ((1+LocalPair.slack n)*G x)^8 := by
  have h := (g.const_mul (1+LocalPair.slack n)).pow 8
  have e : u^8 < ((1+LocalPair.slack n)*u)^8 :=
    pow_lt_pow_left₀ (by linarith [mul_pos (slack_pos n) a]) a.le (by decide)
  filter_upwards [q.eventually_lt h e,p] with x y b
  apply (mul_lt_mul_iff_right₀ (pow_pos b 48)).mp
  refine y.trans_eq ?_
  ring

theorem signal_from_limits [U.NeBot] (a : 0 < u) (d : Tendsto D U (𝓝 0))
    (p : ∀ᶠ x in U, 0 < D x)
    (g : Tendsto (fun x => D x^6 * LocalPair.target l c (pairAt c (D x))) U (𝓝 u))
    (q : Tendsto (fun x => D x^48 * copies l c (pairAt c (D x))) U (𝓝 (u^8))) :
    signal l c 2 := by
  apply LocalPair.signal_iff.mpr
  intro n
  obtain ⟨x,h,j,t,y⟩ := (p.and ((d.eventually_lt_const (half_pos c.pos)).and
    ((large_pair a d g p n).and (eight_bound a g q p n)))).exists
  let w := LocalPair.target l c (pairAt c (D x))
  have z : 0 < w := (Nat.cast_nonneg n).trans_lt t
  have e : 0 < LocalPair.slack n * w := mul_pos (slack_pos n) z
  refine ⟨_,(1+LocalPair.slack n)*w,valid h j,fits h j,?_,?_,?_,y⟩
  · change (n:ℝ) < w at t
    linarith
  · change (1-LocalPair.slack n)*((1+LocalPair.slack n)*w) < w
    linarith only [mul_pos (sq_pos_of_pos (slack_pos n)) z]
  · change w < (1+LocalPair.slack n)*w
    linarith

#print axioms large_pair
#print axioms eight_bound
#print axioms signal_from_limits

end YMCS.Marked.FiniteLevel.MixedUV
