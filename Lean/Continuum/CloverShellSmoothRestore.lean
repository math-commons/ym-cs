import CloverShellSmoothInterpolate
/-! Recover the limit at the unshifted count from the limits at four moving offsets. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {D₀ : ℝ} {jump : Mesh 1 → ℕ}

def armResponse (k : ℤ) (p : Label) (q : Mesh 1) :=
  responseAt k q (A.len q) (E.len q) p (S.len q)

lemma restore_limit {a b c d e f g h : ι → ℂ} {x : ℂ}
    (r : Tendsto a F (𝓝 x)) (t : Tendsto b F (𝓝 x))
    (u : Tendsto c F (𝓝 x)) (v : Tendsto d F (𝓝 x))
    (i : Tendsto e F (𝓝 0)) (j : Tendsto f F (𝓝 0))
    (l : Tendsto g F (𝓝 0)) (m : Tendsto h F (𝓝 0)) :
    Tendsto (fun q => oddFormula (a q) (b q) (c q) (d q) + errorFormula (e q) (f q) (g q) (h q))
      F (𝓝 x) := by
  have y : Tendsto (fun q => oddFormula (a q) (b q) (c q) (d q)) F (𝓝 (oddFormula x x x x)) :=
    ((((r.const_mul (35:ℂ)).sub (t.const_mul (35:ℂ))).add (u.const_mul (21:ℂ))).sub
      (v.const_mul (5:ℂ))).div_const 16
  have z : Tendsto (fun q => errorFormula (e q) (f q) (g q) (h q)) F
      (𝓝 (errorFormula 0 0 0 0)) :=
    ((((i.const_mul (16:ℂ)).add (j.const_mul (29:ℂ))).add (l.const_mul (20:ℂ))).add
      (m.const_mul (5:ℂ))).div_const 16
  have b₀ := y.add z
  rw [odd_constant,show errorFormula 0 0 0 0 = 0 by simp [errorFormula],add_zero] at b₀
  exact b₀

theorem restore_arm (l : ℕ) (p : Label) (c : smallStep L jump) {z : ℂ}
    (v : ∀ j : ℕ, Tendsto (armResponse (advanceArm S c.1 (2*j+1)) A E l p)
      (approach thermalNode L) (𝓝 z)) :
    Tendsto (armResponse S A E l p) (approach thermalNode L) (𝓝 z) := by
  have t (j : ℕ) := fourth_limit (advanceArm S c.1 j) A E l p c
  refine (restore_limit (v 0) (v 1) (v 2) (v 3) (t 0) (t 1) (t 2) (t 3)).congr fun q => ?_
  exact (odd_remainder (responseAt l q (A.len q) (E.len q) p) (jump q) (S.len q)).symm

end Unpaired

end YMCS.Marked.Shell
end
