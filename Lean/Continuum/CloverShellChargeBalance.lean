import CloverShellChargeGeometry
/-! Every one-axis shortening cost has a finite limit at positive physical lengths. -/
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

variable (S U A B : Arm o F)

def rect_size : Period := ![A.size,B.size,S.size]

lemma rect_pos : rect_size S A B ∈ sizes := by
  intro i
  fin_cases i
  · exact A.pos
  · exact B.pos
  · exact S.pos

theorem rect_limit (a : Tendsto (fun j => (o j).a) F (𝓝 0)) :
    Tendsto (rectangle S A B) F (approach thermalNode (rect_size S A B)) := by
  refine tendsto_comap_iff.mpr (a.prodMk_nhds (tendsto_pi_nhds.mpr fun t => ?_))
  have e (Q : Arm o F) (j : ι) : max 1 (Q.len j) = Q.len j :=
    max_eq_right (by have := Q.big j; omega)
  fin_cases t <;> simp only [lengths,rectangle,dim,
    Torus.Bridge.Chart.length,e,rect_size]
  · exact A.reaches
  · exact B.reaches
  · exact S.reaches

theorem arm_limit (a : Tendsto (fun j => (o j).a) F (𝓝 0)) (k : ℤ) :
    ∃ z, Tendsto (fun j => penalty (beta 1 (o j).a) k
      (S.len j) (U.len j) (A.len j) (B.len j)) F (𝓝 z) := by
  obtain ⟨_,p⟩ := balance_limit k (rect_pos U A B) zero_lt_one
  obtain ⟨_,q⟩ := balance_limit k (rect_pos S A B) zero_lt_one
  have e : Tendsto (fun j => (U.len j:ℝ) / S.len j) F (𝓝 (U.size / S.size)) := by
    exact (U.reaches.div S.reaches S.pos.ne').congr fun j =>
      mul_div_mul_left _ _ (o j).pos.ne'
  exact ⟨_,((p.comp (rect_limit U A B a)).sub (e.mul (q.comp (rect_limit S A B a)))).congr
    fun j => (penalty_eq S U A B k j).symm⟩

end Unpaired

end YMCS.Marked.Shell
end
