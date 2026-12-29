import CloverShellOpGrid
/-! All three families of empty trace corrections are bounded simultaneously along the original fixed-period filter. -/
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

def gridCosts (k : ℤ) (r : ℕ) (δ C D E : ℝ) (q : Mesh 1) :=
  ThreeCosts (beta 1 q.a) k r (blocks δ q) (q.sides 2).val (q.sides 0).val (q.sides 1).val C D E

theorem costs_finite (k : ℤ) (r : ℕ) (p : 0 < δ) (h : L ∈ sizes) :
    ∃ C D E : ℝ, 0 < C ∧ 0 < D ∧ 0 < E ∧
      ∀ᶠ q : Mesh 1 in approach thermalNode L, gridCosts k r δ C D E q := by
  let A := physicalArm h 0
  let S := physicalArm h 2
  let U := commonArm r L p
  obtain ⟨C,c,x⟩ := admits_arm (physicalArm h 1) A S p k r
  obtain ⟨D,d,y⟩ := admits_arm A S U p k r
  obtain ⟨E,e,z⟩ := admits_arm S U U p k r
  exact ⟨C,D,E,c,d,e,x.and (y.and z)⟩

def laid (r i : ℕ) (N : Shape) (P : Probe → ℕ → ℝ → Prop) :=
  Grid r i (N 2).val (N 0).val (N 1).val P

theorem on_grid {E H : ℝ} {q : Mesh 1} (p : gridCosts k r δ C D E q)
    (c : 0 < C) (d₀ : 0 < D) (e : 0 < E) (b : 0 < n)
    (v : laid r (blocks δ q) q.sides P f n t)
    (y : ∀ g j u, 0 < j → P g j u →
      readout (beta 1 q.a) k (board r (blocks δ q)) (fill r (blocks δ q) g) ≤
        Real.exp (((2*blocks δ q:ℕ):ℝ)^3 * (B*u+j*H))) :
    readout (beta 1 q.a) k q.sides f ≤ Real.exp (B*t+n*(H+E+D+C)) := by
  have a := grid_bound (beta_pos q).le (blocks_pos δ q) b c.le d₀.le e.le p v y
  rw [identity_dim] at a
  exact a

end Unpaired

end YMCS.Marked.Shell
end
