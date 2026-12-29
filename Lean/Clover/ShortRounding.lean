import SpanPrecision
/-!
# A sharper rounding budget on the original three lengths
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

def limit (r : ℕ) : ℝ := 1 / (2^108 * ((r:ℝ)+1)^9)

lemma smallness (s : ε ≤ limit r) :
    512*ε * ((r:ℝ)+1)^7 ≤ 1 := by
  have z : 1 ≤ (r:ℝ)+1 := by simp
  have a := (le_div_iff₀ (show 0 < (2:ℝ)^108 * ((r:ℝ)+1)^9 by positivity)).mp s
  by_cases b : 0 ≤ ε
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z (by decide : 7 ≤ 9)) b
    linarith only [a,h,mul_nonneg b (by positivity : 0 ≤ ((r:ℝ)+1)^9)]
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge b)) (by positivity)).trans zero_le_one

lemma low (r : ℕ) : limit r ≤ 1/4096 := by
  unfold limit
  apply one_div_le_one_div_of_le (by norm_num)
  have d := one_le_pow₀ (show 1 ≤ (r:ℝ)+1 by simp) (n:=9)
  linarith only [d]

theorem pin_both (h : exp (offset F) ≤ (r:ℝ)+1/8)
    (u : 0 < L) (z : ConvexMesh.fine r ≤ L) (e : 0 ≤ ε) (s : ε ≤ limit r)
    (a : 0 ≤ p ∧ p ≤ 7*offset F) (b : 0 ≤ q ∧ q ≤ 7*offset F)
    (c : Rounds p q L ε) : |p-q| ≤ 100*ε := by
  obtain ⟨v,P⟩ := offset_exp h a.2
  obtain ⟨w,Q⟩ := offset_exp h b.2
  apply c.ends v w u e (smallness s) (one_le_pow₀ (by simp))
  have d : |q-p| ≤ 7*((r:ℝ)+1) := abs_le.mpr
    ⟨by linarith only [a,b,P],by linarith only [a,b,Q]⟩
  refine le_trans (b:=ConvexMesh.fine r) ?_ z
  unfold ConvexMesh.fine
  calc
    _ ≤ 4*(7*((r:ℝ)+1)) * ((r:ℝ)+1)^7 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num)) (by positivity)
    _ = _ := by ring


theorem multiplicities (n : exp (FiveBox.offset (B.logs l j)) ≤ (r:ℝ)+1/8)
    (m : deficit (B.logs l j) ≤ limit r) (z : ConvexMesh.fine r ≤ B.count j) :
    |diff₁ (B.logs l j)| ≤ 100*deficit (B.logs l j) ∧
    |diff₂ (B.logs l j)| ≤ 100*deficit (B.logs l j) := by
  have e := B.deficit_nonneg l j
  have v := offset_split (B.rotation l j)
  have a := (B.positive_line l j 1 1).1
  have b := (B.positive_line l j 1 2).1
  have d := (B.positive_line l j 2 2).1
  have r1 : deficit (B.logs l j) ≤ 1/128 := by linarith only [m,low r]
  have f := B.rounded_between l j (x:=1) (by decide) (by decide) r1
  have g := B.rounded_between l j (x:=2) (by decide) (by decide) r1
  rw [B.h_reverse l j (a:=2) (b:=1) (by decide) (by decide)] at g
  exact ⟨pin_both n (B.count_pos j) z e m
      ⟨a,by linarith only [v,a,b,d]⟩ ⟨b,by linarith only [v,a,b,d]⟩ f,
    pin_both n (B.count_pos j) z e m
      ⟨b,by linarith only [v,a,b,d]⟩ ⟨d,by linarith only [v,a,b,d]⟩ g⟩


#print axioms pin_both
#print axioms multiplicities

end YMCS.Marked.FiniteLevel.WindowTest

