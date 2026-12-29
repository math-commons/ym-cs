import WaveSelection
/-!
# It suffices to prove the changes of cut at polynomial degree
Compactness preserves all the scalar identities, with no estimates
on the shifted traces as the approximation degree increases.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open ShortTrace

structure Exact (W : Shifts) : Prop where
  half : ∀ t x y, 0 < t → 0 < x → 0 < y → W t (2*x) y x = W x (2*t) y t
  third : ∀ t x, 0 < t → 0 < x → PositiveSum (fun y => (W t (2*x) y x).re)
  recut : ∀ c d y u : ℕ, 0 < c → 0 < d → Even d → 2 ≤ y → Odd u → u < d →
    ∀ m : ℤ, Int.ModEq (d:ℤ) ((u:ℤ)*m) 1 →
      W 1 (c*d) y (c*u) = W c d y m

structure Realizes (W : Shifts) (A : Sectors) : Prop where
  pieces : ∀ x y, 0 < x → 0 < y → Even x → ∀ s, PositiveSum (A x y s)
  read : ∀ t x y, 0 < t → 0 < x → 0 < y → Even x → ∀ m : ℤ,
    W t x y m = wave (A x y) t m

variable {B : Schedule} {l j : ℕ} {A : ℕ → Sectors} {φ : ℕ → ℕ} {V : Sectors}
    {W : ℕ → Shifts}

lemma Selects.read (b : Selects A φ V) (w : ∀ n, Realizes (W n) (A n))
    {t x y : ℕ} (p : 0 < t) (q : 0 < x) (r : 0 < y) (v : Even x) (m : ℤ) :
    Tendsto (fun n => W (φ n) t x y m) atTop (𝓝 (induced V t x y m)) :=
  (b.waves p q r v m).congr (fun n => ((w (φ n)).read _ _ _ p q r v m).symm)

lemma Selects.geometry (b : Selects A φ V) (w : ∀ n, Realizes (W n) (A n))
    (g : ∀ n, Exact (W n)) : Geometry (induced V) := by
  constructor
  · intro t x y p q r
    have h := (b.read w p (show 0 < 2*x by omega) r (even_two_mul x) x).congr
      (fun n => (g (φ n)).half t x y p q r)
    exact tendsto_nhds_unique h (b.read w q (by omega) r (even_two_mul t) t)
  · intro t x p q
    refine ⟨fun n y => (W (φ n) t (2*x) y x).re,fun n => (g (φ n)).third t x p q,?_⟩
    exact fun y r => Complex.continuous_re.continuousAt.tendsto.comp
      (b.read w p (by omega) r (even_two_mul x) x)
  intro c d y u p q e v i z m o
  have r : 0 < y := by omega
  have h := (b.read w one_pos (Nat.mul_pos p q) r (e.mul_left c) (c*(u:ℤ))).congr
    (fun n => (g (φ n)).recut c d y u p q e v i z m o)
  exact tendsto_nhds_unique h (b.read w p q r e m)

lemma wave_zero {x : ℕ} (a : Fin x → ℕ → ℝ) (t : ℕ) :
    (wave a t 0).re = ∑ s, a s t := by
  simp [wave,angle,Complex.re_sum]

theorem finite_criterion (w : ∀ n, ∃ a, Realizes (W n) a) (g : ∀ n, Exact (W n))
    (k : ∀ t x y, 0 < t → 0 < x → 0 < y → Even x →
      Tendsto (fun n => (W n t x y 0).re) atTop (𝓝 (primed (B.logs l j) (t,x,y))))
    (r : ℕ) : B.Identities l j r := by
  choose a d using w
  have s : Approximates (B.logs l j) a := by
    refine ⟨fun n => (d n).pieces,?_⟩
    intro t x y p q v e
    exact (k t x y p q v e).congr (fun n => by
      rw [(d n).read t x y p q v e,wave_zero])
  obtain ⟨f,m,y,b⟩ := s.select
  exact (b.resolution m s).identities (b.geometry d g) r

end Momentum

#print axioms Momentum.Selects.read
#print axioms Momentum.Selects.geometry
#print axioms Momentum.wave_zero
#print axioms Momentum.finite_criterion

end FiveBox
end YMCS.Marked.FiniteLevel
