import CloverShellCoarsePlane
/-! A uniform cost for a strip containing multiple marks, including simultaneous times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def PlanePrice (β : ℝ) (l n i m b : ℕ) (B : ℝ) :=
  ∀ f j u, block (radius n) 2 f → 0 < j →
    Plate (radius n) i m b (manyLit β n i) f j u → Charged β l m b i B (radius n) f j u

theorem plane_price {H K : ℝ} {l : ℕ}
    (p : 0 < β) (h : 0 < i) (c : 0 ≤ C) (d : 0 ≤ D) (a : 0 ≤ K) (e : 0 ≤ H)
    (q₁ : Admits β l m (span (radius n) i) b (radius n) i C)
    (q₀ : Admits β l (span (radius n) i) (span (radius n) i) m (radius n) i D)
    (z : penalty β l (2*i) (span (radius n) i) m b ≤ K)
    (q : tiltedCube β H (4*(n+1)*i) (Torus.gauge β)) (w : Real.log β ≤ (i:ℝ)^3) :
    PlanePrice β l n i m b (overhead l n H+D+C+K+1) := by
  intro f j u v t y
  refine charged_of_read p.le l m b h v ?_
  have b₀ := plane_bound (B:=-1/32) (H:=overhead l n H) p.le h t c d q₁ q₀ y
    (fun _ _ _ g f => group_leaf p _ h q w g f e)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right b₀ (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_lt_exp]
  have p₀ : 1 ≤ ((2*i:ℕ):ℝ)*(j:ℝ) := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ 2*i by omega))
      (by exact_mod_cast t)
  nlinarith only [z,p₀, mul_le_mul_of_nonneg_right p₀ a]
end Unpaired

end YMCS.Marked.Shell
end
