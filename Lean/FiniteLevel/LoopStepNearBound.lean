import LoopStepNearGeom
/-!
# A backward estimate using only a finite prefix of small forcing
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

namespace Step
open Reference Vacuum.Forest

namespace Near

variable {η ρ : ℝ}

structure Rec (η ρ : ℝ) : Prop where
  p : 0 ≤ η
  q : 2*η < 1
  r : 0 ≤ ρ
  w : 4*ρ ≤ 1-2*η

variable {T : ℕ → ℝ} {ε : ℝ}

theorem Rec.backward (g : Rec η ρ) (e : 0 ≤ ε) {R : ℕ}
    (u : ∀ v, R ≤ v → T v ≤ ε * 2^v)
    (v : ∀ i, i < R → ∃ n, T i ≤ ε/2 +
            ρ * ∑ j ∈ range n, η^j * T (i+1+j)) :
    ∀ i, T i ≤ ε * 2^i := by
  suffices ∀ k i, R ≤ i+k → T i ≤ ε * 2^i from fun i => this R i (by omega)
  intro k
  induction k with
  | zero => simpa using u
  | succ k ih =>
    intro i hi
    by_cases l : R ≤ i
    · exact u i l
    obtain ⟨n,w⟩ := v i (by omega)
    have t := upper_tail g.p g.q g.r g.w n i T e (fun j hj => ih j (by omega))
    have q : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
    linarith only [w,t,mul_le_mul_of_nonneg_left q e]

theorem Rec.finite (g : Rec η ρ) (e : 0 < ε) {M : ℝ}
    (u : ∀ i, T i ≤ M) {R : ℕ} (w : M ≤ ε*2^R)
    (v : ∀ i, i < R → ∃ n, T i ≤ ε/2 +
            ρ * ∑ j ∈ range n, η^j*T (i+1+j)) :
    ∀ i, T i ≤ ε * 2^i :=
  g.backward e.le (fun i h => (u i).trans (w.trans
     (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) e.le))) v

end Near
end Step

#print axioms Step.Near.Rec.backward
#print axioms Step.Near.Rec.finite

end YMCS.Torus.WilsonLoop.Time
