import CloverShellCoarseRound
/-! Convergence against the one rounded comparison cube recovers every rectangular subtraction on the same sparse grid. -/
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

def blockNode (θ : ℝ) (L : Period) :=
  approach thermalNode L ⊓ Filter.principal {q : Mesh 1 |
    ∀ d, powerStride θ q ∣ (q.sides d).val}

def onBlocks (θ : ℝ) (l : ℕ) (q : Mesh 1) :=
  firstReal l q - firstReal l (roundCube θ q)

def BlockFirst (θ : ℝ) (l : ℕ) :=
  ∀ L ∈ sizes, ∃ z, Tendsto (onBlocks θ l) (blockNode θ L) (𝓝 z)

lemma rect_block {θ : ℝ} (v : MultipleCounts S A E (powerStride θ)) :
    Tendsto (rectangle S A E) (approach thermalNode L) (blockNode θ (rect_size S A E)) := by
  refine tendsto_inf.mpr ⟨rect_limit S A E (spacing L),
    tendsto_principal.mpr (Eventually.of_forall fun q => ?_)⟩
  intro d
  have c (Q : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L)) :
      max 1 (Q.len q) = Q.len q := max_eq_right (by have := Q.big q; omega)
  fin_cases d <;> simp only [rectangle,dim,Torus.Bridge.Chart.length,c]
  · exact v.2.1 q
  · exact v.2.2 q
  · exact v.1 q

theorem block_to_sparse {θ : ℝ} {l : ℕ} (v : BlockFirst θ l) : SparseEstimate l (powerStride θ) := by
  intro L a
  obtain ⟨x,t⟩ := v L a
  obtain ⟨y,u⟩ := v (fun _ => 1) (fun _ => one_pos)
  refine ⟨x-y,?_⟩
  intro S A E U V W c d g h
  have z := rect_block S A E g
  have w := rect_block U V W h
  rw [c] at z
  rw [d] at w
  refine ((t.comp z).sub (u.comp w)).ofReal.congr fun q => ?_
  have e : roundCube θ (rectangle S A E q) = roundCube θ (rectangle U V W q) := rfl
  simp only [Function.comp_apply,onBlocks,e,sub_sub_sub_cancel_right,Complex.ofReal_sub,
    first_real,pair_eq,Pi.sub_apply]
  rfl
end Unpaired

end YMCS.Marked.Shell
end
