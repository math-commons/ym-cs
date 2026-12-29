import LoopMarkedParity

/-!
# Extracting a homogeneous coefficient of a countable occurrence series
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries


variable {α : Type} (d : (α →₀ ℕ) → ℕ)

    (v : YMCS.Evaluation.Value (α →₀ ℕ)) (n : ℕ) (X : Taylor α)

def mode (m : α →₀ ℕ) : ℂ := if d m = n then v.atM m else 0

lemma bounded_mode (m : α →₀ ℕ) : ‖mode d v n m * entry m X‖ ≤ ‖entry m X‖ := by
  rw [mode]
  split
  · exact YMCS.Evaluation.bounded v m X
  simp

lemma converges_mode : Summable (fun m => mode d v n m * entry m X) :=
  (absolute X).1.of_norm_bounded fun m => bounded_mode d v n X m

def sample : Taylor α →L[ℝ] ℂ := LinearMap.mkContinuous
  ({ toFun := fun Y => ∑' m, mode d v n m * entry m Y
     map_add' := by
       intro A B
       simp only [AbsoluteSeries.add,mul_add]
       exact (converges_mode d v n A).tsum_add (converges_mode d v n B)
     map_smul' := by
       intro c A
       simp only [AbsoluteSeries.scale,mul_smul_comm,RingHom.id_apply]
       exact ((converges_mode d v n A).hasSum.const_smul c).tsum_eq } : Taylor α →ₗ[ℝ] ℂ)
  1 (fun Y => by
    rw [one_mul]
    exact (tsum_of_norm_bounded (absolute Y).1.hasSum
      (fun m => bounded_mode d v n Y m)).trans (absolute Y).2)

lemma has_mode : HasSum (fun m => if d m = n then v.atM m * entry m X else 0)
    (sample d v n X) := by
  refine (converges_mode d v n X).hasSum.congr_fun ?_
  intro m
  simp only [mode,ite_mul,zero_mul]

lemma sample_atom (m : α →₀ ℕ) (z : ℂ) :
    sample d v n (atom m z) = if d m = n then v.atM m * z else 0 := by
  rw [← (has_mode d v n _).tsum_eq,tsum_eq_single m]
  · rw [SpatialCost.readAtom,if_pos rfl]
  intro i h
  rw [SpatialCost.readAtom,if_neg h.symm]
  simp

lemma sample_one (zero : d 0 = 0) : sample d v n 1 = if n = 0 then 1 else 0 := by
  have e : (1 : Taylor α) = atom 0 1 := by
    rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one]
  simp only [e,sample_atom,zero,v.zero,mul_one,eq_comm (a:=0) (b:=n)]

#print axioms bounded_mode
#print axioms converges_mode
#print axioms has_mode
#print axioms sample_atom
#print axioms sample_one
end YMCS.Torus.WilsonLoop.Marked.High
