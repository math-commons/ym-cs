import RealTests

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

namespace Scalar
variable {X J L : Type*} [Fintype X] (F : Series X)

open Filter
open scoped Topology
def put (u : X → ℝ) := fun i => const Empty (u i)

lemma faithful : Function.Injective (const Empty) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z h
  exact norm_eq_zero.mp ((norm_atom (0 : Empty →₀ ℕ) z).symm.trans
    ((congrArg norm h).trans norm_zero))

lemma cont : Continuous (const Empty) :=
  (AddMonoidHomClass.lipschitz_of_bound _ 1 fun z => by rw [one_mul]; exact (norm_atom _ _).le).continuous

omit [Fintype X] in
lemma down (u : X → ℝ) (s : ℝ) : put (s • u) = s • put u := by
  funext i
  simp only [put,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  change atom (0 : Empty →₀ ℕ) ((s:ℂ)*u i) = s • atom (0 : Empty →₀ ℕ) (u i)
  rw [atom,atom,← UniformSpace.Completion.coe_smul]
  congr 1
  rw [AddMonoidAlgebra.smul_single,Complex.real_smul]

omit [Fintype X] in
lemma push (u v : X → ℝ) : put (u+v) = put u + put v := by
  ext i; simp [put]

omit [Fintype X] in
lemma cont_put : Continuous (put (X := X)) :=
  continuous_pi fun i => cont.comp (Complex.continuous_ofReal.comp (continuous_apply i))

theorem subform (d : ℕ) (u : X → ℝ) : const Empty (jetC F d u) = jet F (put u) d := by
  rw [jetC,change F d (RingHom.id ℂ) (cast u) (const Empty) (const Empty) (put u) (fun _ => rfl) (fun _ => rfl),equals]

/-- The ordinary complex scalar function on real normalized inputs. -/
def value (u : X → ℝ) := ∑' m, entry m F * ∏ z ∈ slots m, (u z.1 : ℂ)

omit [Fintype X] in
theorem represents (u : X → ℝ) (h : ∀ i, |u i| ≤ 1) :
    subst F (put u) = const Empty (value F u) := by
  have e : Summable (fun m => entry m F * ∏ z ∈ slots m, (u z.1 : ℂ)) := by
    refine (absolute F).1.of_norm_bounded ?_
    intro m
    rw [norm_mul,norm_prod]
    exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
      (fun i _ => by simpa using h i.1))
  refine (HasSum.tsum_eq ?_)
  apply (e.hasSum.map (const Empty) cont).congr_fun
  intro m
  simp only [block,Function.comp_apply,map_mul,map_prod]
  rfl

end Scalar

end
end YMCS.Ward
