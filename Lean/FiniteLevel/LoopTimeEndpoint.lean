import LoopTimeStride
/-!
# One-sided lattice increments control continuum endpoint secants
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal
open History
variable {s τ : ℝ≥0} {D : ℝ}

def StepBound (G : Grid I) (f : Filter I) (l i : ℕ) (s : ℝ≥0) (x : History) (D : ℝ) : Prop :=
  ∃ᶠ j in f, (stepIncrement (G.beta j) l (G.loops j) i (G.waiting s x j)).re ≤ D * G.mesh j

lemma Grows.tick_real (d : G.Grows f) (b : 0 < t) :
    Tendsto (fun j => G.mesh j * (G.ticks j t:ℝ)) f (𝓝 t) := by
  simpa only [At,Int.cast_natCast] using d.tick b

lemma scale_secant {a n h x y e D : ℝ} (p : 0 ≤ a) (u : 0 ≤ n) (v : 0 ≤ h)
    (b : n * (x-y) ≤ h * (2 + n * e / 2)) (q : e ≤ D * a) :
    (a * n) * (x-y) ≤ (a * h) * (2 + (a*n) * D / 2) := by
  rw [mul_assoc,mul_assoc a h]
  refine mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left ?_ v)) p
  have z := mul_le_mul_of_nonneg_left q u
  linarith only [z]

theorem HasLimit.endpoint (a : G.HasLimit f l S) {i : ℕ} {x : History}
    (q : G.StepBound f l i s x D) (c : t+t < s) (u : 0 < τ) (b : (τ:ℝ) ≤ t) :
    let y := History.mark i (later s x)
    t * ((overlap S y y).re - (overlap S y (later τ y)).re) ≤ (τ:ℝ) * (2 + t*D/2) := by
  let y := History.mark i (later s x)
  have d := a.grows
  have v : 0 < t := lt_of_lt_of_le (show (0:ℝ) < τ from u) b
  have e := d.tick_real v
  have h := d.tick_real (show (0:ℝ) < τ from u)
  have k := e.mul ((a.rest y).sub (a.tick y u))
  have g := h.mul (tendsto_const_nhds (x:=(2:ℝ)) |>.add ((e.mul_const D).div_const 2))
  refine le_of_tendsto_of_tendsto_of_frequently k g ?_
  have r := ((d.even.and d.thermal).and d.pos).and (d.buffered v c x)
  refine (Frequently.and_eventually q r).mono fun j z => ?_
  obtain ⟨w,⟨⟨e₁,e₂⟩,p⟩,m⟩ := z
  have o := secant l (G.loops j) e₁ e₂ i m (G.tick_le b p)
  have z := scale_secant p.le (by positivity) (by positivity) o w
  simp only [rebound,y,History.mark,put,retime_cons,symClock_zero]
  exact z

end Grid

#print axioms Grid.Grows.tick_real
#print axioms Grid.scale_secant
#print axioms Grid.HasLimit.endpoint

end YMCS.Torus.WilsonLoop.Time
