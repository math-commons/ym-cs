import DepthWeighted

/-! Pointwise comparison on the doubled lower pattern only. The complex
constant subtracted from each log per site is arbitrary. -/
set_option autoImplicit false
open Real Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements Bridge.Chart ShortTrace
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
open YMCS.Depth
variable {l m : ℕ+} {k : ℤ} {τ R t x y V b σ : ℝ}
open Vacuum.Comparison Vacuum.Slice.Continuation Vacuum.Forest.Repeated
open MeasureTheory
variable {r : Recipe l τ k} {P : ℝ → Shape} {M H : Shape}
variable {B F ε : ℝ} {n n' : ℕ}

variable {Y Y' : Laws H} {K δ : ℝ} {χ : ℂ}

def Near (r : Recipe l τ k) {M H : Shape} (s : Rect M H)
    (Y Y' : Laws H) (χ : ℂ) (δ : ℝ) :=
  ∀ u, ‖topLog r.setup s Y' u - topLog r.setup s Y u - χ‖ ≤ δ

def adjust (M : Shape) (χ : ℂ) := Complex.exp (-((Vacuum.Forest.count M : ℂ)*χ))

lemma double_adjust (M : Shape) (χ : ℂ) : adjust (twiceTime M) χ = adjust M χ^2 := by
  rw [adjust,adjust,twice_count,sq,← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma Near.down {G : Shape} {s : Rect M H} (a : Near r s Y Y' χ δ)
    (u : Rect G M) : Near r (ahead u s) Y Y' χ δ := by
  intro z
  simpa only [top_composes] using a (pulledBox u z)

lemma Near.swap {s : Rect M H} (a : Near r s Y Y' χ δ) : Near r s Y' Y (-χ) δ := by
  intro u
  rw [show topLog r.setup s Y u - topLog r.setup s Y' u - -χ =
    -(topLog r.setup s Y' u - topLog r.setup s Y u - χ) by ring,norm_neg]
  exact a u

lemma Near.relative {s : Rect M H} (a : Near r s Y Y' χ δ)
    (i : Lower r M Y K) (j : Lower r M Y' K)
    (q : Vacuum.Forest.count M*δ ≤ 1) :
    YMCS.Depth.Relative (prior M) (topCap r.setup s Y) (topCap r.setup s Y')
      (adjust M χ) (2*(Vacuum.Forest.count M*δ)) := by
  apply YMCS.Depth.Relative.of_pointwise (i.at_rect s).1 (j.at_rect s).1
  intro U
  unfold topCap RegularCover.glue
  split
  · simp only [adjust,RegularCover.weightAt,← Complex.exp_add]
    apply close_exp _ q
    rw [show ∀ x y : ℂ, -((Vacuum.Forest.count M:ℂ)*χ) + (Vacuum.Forest.count M:ℂ)*x - (Vacuum.Forest.count M:ℂ)*y =
      (Vacuum.Forest.count M:ℂ)*(x-y-χ) by intros; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Vacuum.Forest.count_pos M)]
    exact mul_le_mul_of_nonneg_left (a _) (Vacuum.Forest.count_pos M).le
  · simp

/-- Pricing the whole error by the number of sites of the double. -/
structure Allow (M : Shape) (K δ ε : ℝ) : Prop where
  pos : 0 ≤ δ
  cost : 0 ≤ K
  small : Vacuum.Forest.count (twiceTime M)*δ ≤ 1
  threshold : K*(2*(Vacuum.Forest.count (twiceTime M)*δ)) ≤ 1/2
  price : 8*K*(Vacuum.Forest.count (twiceTime M)*δ) ≤ ε

theorem Near.pair {s : Rect (twiceTime M) H} (a : Near r s Y Y' χ δ)
    (w : Allow M K δ ε) (i : Lower r M Y K) (j : Lower r M Y' K)
    (u : Lower r (twiceTime M) Y K) (v : Lower r (twiceTime M) Y' K) :
    PairError r M Y Y' K ε := by
  have h := mul_nonneg (Vacuum.Forest.count_pos M).le w.pos
  have e := w.small
  have p := w.price
  have q := w.threshold
  rw [twice_count] at e p q
  have b := (a.down (twoFold M)).relative i j (by linarith only [e,h])
  have c := a.relative u v w.small
  rw [double_adjust] at c
  have x := mul_nonneg w.cost h
  refine ⟨_,s,adjust M χ,_,_,Complex.exp_ne_zero _,by linarith only [h],?_,?_,w.threshold,?_,b,c⟩
  · rw [twice_count]
    linarith only [h]
  · linarith only [x,q]
  · rw [twice_count]
    linarith only [p]

theorem Near.rise {s : Rect (twiceTime M) H} (a : Near r s Y Y' χ δ)
    (w : Allow M K δ ε) (i : Lower r M Y K) (j : Lower r M Y' K)
    (u : Lower r (twiceTime M) Y K) (v : Lower r (twiceTime M) Y' K) :
    RiseError r M Y Y' K ε := by
  have h := mul_nonneg (Vacuum.Forest.count_pos M).le w.pos
  have e := w.small
  have p := w.price
  rw [twice_count] at e p
  have b := (a.down (twoFold M)).relative i j (by linarith only [e,h])
  have c := a.swap.relative v u w.small
  have t : adjust (twiceTime M) (-χ) = (adjust M χ^2)⁻¹ := by
    rw [← double_adjust]
    simp only [adjust,mul_neg,neg_neg,Complex.exp_neg,inv_inv]
  rw [t] at c
  have x := mul_nonneg w.cost h
  refine ⟨_,s,adjust M χ,_,_,Complex.exp_ne_zero _,by linarith only [h],?_,?_,b,c⟩
  · rw [twice_count]
    linarith only [h]
  · rw [twice_count]
    linarith only [x,p]

end
end YMCS.Torus.ObservationGrid
