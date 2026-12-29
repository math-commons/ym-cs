import BroadSides

/-!
# Keep the lower spatial threshold fixed through every time doubling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Broad
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open LimitRank (side)
variable {κ K A D μ : ℝ} {σ : Spectrum F}

lemma cool (p : 0 < κ) (i : 0 < t)
    (c : Covers σ r t κ (2*K) ε) :
    Covers σ r (2*t) (κ/2) K (ε^2) := by
  intro x hx y hy
  have m : 2*x ∈ Set.Icc κ (2*(2*K)) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have n : 2*y ∈ Set.Icc κ (2*(2*K)) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have w := σ.heat _ _ (mul_pos (p.trans_le m.1) i) (mul_pos (p.trans_le n.1) i)
  rw [Spectrum.value,show x*(2*t) = 2*x*t by ring,show y*(2*t) = 2*y*t by ring]
  exact (thermal_double w i _).trans
    (pow_le_pow_left₀ (u_nn (thermal_list w i) _) (c _ m _ n) _)

lemma advance (p : 0 < κ) (h : κ ≤ 1) (k : degree r ≤ K)
    (j : 0 < r) (i : 0 < t) (b : 0 < M)
    (c : Covers σ r t κ K (allowance r M t)) :
    Covers σ r (2*t) (κ/2) K (allowance r M (2*t)) := by
  rw [allowance_double]
  exact cool p i (grow p h k j i (allowance_pos ..).le (allowance_small j b i) c)

theorem along (i : 0 < T) (j : 0 < r) (b : 0 < M)
    (c : σ.test r T (allowance r M T)) (n : ℕ) :
    Covers σ r (side T n) (T/side T n) (degree r) (allowance r M (side T n)) := by
  induction n with
  | zero => simpa [side,div_self i.ne',Covers,Spectrum.test] using c
  | succ n ih =>
    have v := side_pos i n
    have p : T ≤ side T n := by simpa [side] using side_mono i (Nat.zero_le n)
    rw [side_succ,show T/(2*side T n) = T/side T n/2 by field_simp]
    exact advance (div_pos i v) ((div_le_one v).mpr p) le_rfl j v b ih

#print axioms cool
#print axioms advance
#print axioms along

end YMCS.Five.Exterior.Broad
