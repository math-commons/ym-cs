import ShortSums
import ShortLimit
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

def Moments (f : ℕ → ℝ) :=
  ∃ w : ℕ → ℕ → ℝ, (∀ i, PositiveSum (w i)) ∧
    ∀ n, 0 < n → Tendsto (fun i => w i n) atTop (𝓝 (f n))

lemma Moments.error (h : Moments f) (y : 0 < u) (z : f u < 1)
    (a : u+2*k ≤ q) :
    |f (q+3*k) - truncate f q k| ≤ (1/2)^k := by
  obtain ⟨w,p,g⟩ := h
  have t := truncate_tendsto (z := w) (q := q) (k := k) (f := f)
    (fun j _ _ => g _ (by omega))
  exact le_of_tendsto (((g (q+3*k) (by omega)).sub t).abs)
    (((g u y).eventually (gt_mem_nhds z)).mono (fun i e => (p i).error y e.le a))

lemma Moments.middle (h : Moments f) {a b c : ℕ} (x : 0 < a) (y : 0 < c)
    (e : b+b = a+c) : f b ^ 2 ≤ f a * f c := by
  obtain ⟨w,p,g⟩ := h
  exact le_of_tendsto_of_tendsto ((g b (by omega)).pow 2) ((g a x).mul (g c y))
    (Eventually.of_forall fun i => (p i).middle x y e)

open Bridge.Chart YMCS.StripPrice.Cut
theorem signed {β : ℝ} (p : 0 ≤ β) (K : ℤ) (a b : ℕ) (y : 0 < m) (w : ℝ) :
    Moments (fun n => exp (n*w) * (Z (dim (n*m) a b) β K).re) := by
  refine ⟨fun j n => exp (n*w) * signedSum β K.natAbs j (dim (n*m) a b),?_,?_⟩
  · intro j
    obtain ⟨H,t⟩ := signed_panel p j K.natAbs a b
    let F := frame H.positive
    refine ⟨H.J,H.fin,fun i => exp w * F.e i ^ m,
      fun i => mul_nonneg (exp_pos _).le (pow_nonneg (F.nn i) _),?_⟩
    intro n u
    have d := t (n*m) (Nat.mul_pos u y)
    rw [F.trace,Complex.ofReal_inj] at d
    dsimp only
    rw [← d,exp_nat_mul,mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_pow,← pow_mul,mul_comm m n]
  intro n _
  exact (signed_limit p K _).const_mul _

end
end YMCS.Torus.ShortTrace
