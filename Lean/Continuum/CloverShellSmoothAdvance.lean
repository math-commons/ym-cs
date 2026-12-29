import CloverShellSmoothFinite
/-! A growing integer increment is allowed as long as its physical length converges. -/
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

def Reaches (L : Period) (jump : Mesh 1 → ℕ) (D : ℝ) :=
  0 ≤ D ∧ Tendsto (fun q : Mesh 1 => q.a*(jump q:ℝ)) (approach thermalNode L) (𝓝 D)

lemma fixed_jump (L : Period) (d : ℕ) : Reaches L (fun _ => d) 0 := by
  refine ⟨le_rfl,?_⟩
  simpa only [zero_mul] using (spacing L).mul_const (d:ℝ)

def advanceArm (t : Reaches L jump D₀) (j : ℕ) :
    Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L) :=
  ⟨fun q => S.len q + j*jump q,fun q => (S.big q).trans (Nat.le_add_right _ _),
    S.size + j*D₀,add_pos_of_pos_of_nonneg S.pos (mul_nonneg (Nat.cast_nonneg _) t.1),by
      refine (S.reaches.add (t.2.const_mul (j:ℝ))).congr fun q => ?_
      simp only [id_eq,Nat.cast_add,Nat.cast_mul]
      ring⟩

lemma floor_arm (k : ℤ) (p : 0 < δ) (t : Reaches L jump D₀) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      D ≤ ‖pay (beta 1 q.a) k (A.len q) (E.len q) (2*blocks δ q) (S.len q + j*jump q)‖ := by
  obtain ⟨C,_,v⟩ := bound_arm (commonArm 0 L p) (advanceArm S t j) A E k
  refine ⟨Real.exp (-C),Real.exp_pos _,?_⟩
  filter_upwards [v] with q a
  rw [zero_arm] at a
  rw [pay,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (abs_le.mp a).1

end Unpaired

end YMCS.Marked.Shell
end
