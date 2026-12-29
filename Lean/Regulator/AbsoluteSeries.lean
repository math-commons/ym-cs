import CountableRows
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Completion

/-!
The completion in the sum of absolute coefficients. The indexing
monoid can be all finite multisets on a countable set of vertices.
Individual occurrence weights are included in the scalar coefficients.
-/

namespace YMCS.AbsoluteSeries
open AddMonoidAlgebra Finset UniformSpace TopologicalSpace
noncomputable section

variable {M : Type*} [AddCommMonoid M]

abbrev Poly (M : Type*) [AddCommMonoid M] := AddMonoidAlgebra ℂ M

def toLp (M : Type*) [AddCommMonoid M] : Poly M →ₗ[ℂ] lp (fun _ : M => ℂ) 1 where
  toFun x := ⟨fun i => x.coeff i,memℓp_gen (by
    simp only [ENNReal.toReal_one,Real.rpow_one]
    exact summable_of_ne_finset_zero (s := x.coeff.support) (fun i hi => by
      rw [Finsupp.notMem_support_iff.mp hi,norm_zero]))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective : Function.Injective (toLp M) := by
  intro x y h
  ext i
  exact congrArg (fun v : lp (fun _ : M => ℂ) 1 => v i) h

scoped instance additive : NormedAddCommGroup (Poly M) :=
  NormedAddCommGroup.induced _ _ (toLp M) injective

theorem size (x : Poly M) : ‖x‖ = ∑ i ∈ x.coeff.support, ‖x.coeff i‖ := by
  change ‖toLp M x‖ = _
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one,Real.rpow_one,div_one]
  change (∑' i, ‖x.coeff i‖) = _
  refine tsum_eq_sum (s := x.coeff.support) ?_
  intro i hi
  rw [Finsupp.notMem_support_iff.mp hi,norm_zero]

theorem basis (m : M) (z : ℂ) : ‖single m z‖ = ‖z‖ := by
  classical
  by_cases hz : z = 0
  · simp [hz]
  rw [size,coeff_single,Finsupp.support_single _ hz,sum_singleton,Finsupp.single_eq_same]

theorem expand (x : Poly M) : (∑ i ∈ x.coeff.support, single i (x.coeff i)) = x :=
  sum_coeff_single x

theorem product (x y : Poly M) : ‖x*y‖ ≤ ‖x‖*‖y‖ := by
  calc
    _ = ‖(∑ i ∈ x.coeff.support, single i (x.coeff i)) *
        (∑ j ∈ y.coeff.support, single j (y.coeff j))‖ := by rw [expand,expand]
    _ ≤ _ := by
      rw [sum_mul,size x,size y,sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [mul_sum,mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [single_mul_single,basis,norm_mul]

scoped instance ring : NormedCommRing (Poly M) where
  dist_eq a b := dist_eq_norm_neg_add a b
  norm_mul_le := product

scoped instance algebra : NormedAlgebra ℂ (Poly M) where
  norm_smul_le c a := by
    change ‖toLp M (c • a)‖ ≤ ‖c‖ * ‖toLp M a‖
    rw [map_smul,norm_smul]

scoped instance realAlgebra : NormedAlgebra ℝ (Poly M) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

scoped instance unit : NormOneClass (Poly M) where
  norm_one := by rw [one_def,basis,norm_one]

scoped instance countable [Countable M] : SecondCountableTopology (Poly M) := by
  have sep : SeparableSpace (Poly M) := by
    rw [← isSeparable_univ_iff]
    let f (i : M) : Poly M := single i 1
    have sp := (Set.countable_range f).isSeparable.span (R := ℂ)
    refine sp.mono (fun x _ => ?_)
    have strong : ∑ i ∈ x.coeff.support, single i (x.coeff i) ∈
        Submodule.span ℂ (Set.range f) := by
      apply Submodule.sum_mem
      intro i _
      have h : f i ∈ Submodule.span ℂ (Set.range f) :=
        Submodule.subset_span (Set.mem_range_self i)
      simpa [f] using Submodule.smul_mem _ (x.coeff i) h
    rwa [expand] at strong
  exact UniformSpace.secondCountable_of_separable _

abbrev A (M : Type*) [AddCommMonoid M] := Completion (Poly M)

scoped instance rat : NormedAlgebra ℚ (A M) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

scoped instance normalized : NormOneClass (A M) where
  norm_one := by rw [← Completion.coe_one, Completion.norm_coe,norm_one]

scoped instance meas : MeasurableSpace (A M) := borel _
scoped instance borelSpace : BorelSpace (A M) := ⟨rfl⟩

def atom (m : M) (c : ℂ) : A M := (single m c : Poly M)

theorem norm_atom (m : M) (c : ℂ) : ‖atom m c‖ = ‖c‖ := by
  rw [atom,Completion.norm_coe,basis]

theorem atom_mul (m n : M) (z w : ℂ) : atom m z * atom n w = atom (m+n) (z*w) := by
  rw [atom,atom,atom,← Completion.coe_mul,single_mul_single]

theorem finite (x : Poly M) (s : Finset M) :
    ∑ i ∈ s, ‖x.coeff i‖ ≤ ‖x‖ := by
  classical
  rw [size]
  have h : ∑ i ∈ s ∪ x.coeff.support, ‖x.coeff i‖ =
      ∑ i ∈ x.coeff.support, ‖x.coeff i‖ := by
    refine (sum_subset subset_union_right ?_).symm
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,norm_zero]
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => norm_nonneg _

def point (m : M) : Poly M →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun x => x.coeff m
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Poly M →ₗ[ℝ] ℂ)
    1 (by
      intro x
      simpa using finite x {m})

def entry (m : M) : A M → ℂ := Completion.extension (point m)

@[simp]
theorem read (m : M) (x : Poly M) : entry m (x : A M) = x.coeff m :=
  Completion.extension_coe (point m).uniformContinuous x

theorem continuous (m : M) : Continuous (entry m) := Completion.continuous_extension

theorem selection (x : A M) (s : Finset M) : ∑ i ∈ s, ‖entry i x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_finsetSum _ (fun i _ => (continuous i).norm)) continuous_norm
  | ih x => simpa only [read,Completion.norm_coe] using finite x s

theorem absolute (x : A M) :
    Summable (fun i => ‖entry i x‖) ∧ ∑' i, ‖entry i x‖ ≤ ‖x‖ :=
  ⟨summable_of_sum_le (fun _ => norm_nonneg _) (selection x),
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (selection x)⟩

theorem add (m : M) (x y : A M) :
    entry m (x+y) = entry m x + entry m y := by
  induction x,y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq ((continuous m).comp (continuous_fst.add continuous_snd))
      (((continuous m).comp continuous_fst).add ((continuous m).comp continuous_snd))
  | ih x y =>
    rw [← Completion.coe_add,read,read,read]
    rfl

theorem scale (m : M) (c : ℝ) (x : A M) :
    entry m (c • x) = c • entry m x := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((continuous m).comp (continuous_id.const_smul c :
      Continuous (fun z : A M => c • z))) ((continuous m).const_smul c)
  | ih x =>
    rw [← Completion.coe_smul,read,read]
    rfl

def projection (m : M) : A M →L[ℝ] ℂ :=
  ⟨⟨⟨entry m, add m⟩,scale m⟩,continuous m⟩

def synthesis (x : A M) := ∑' m, atom m (entry m x)

theorem parts (x : A M) : Summable (fun m => atom m (entry m x)) :=
  (absolute x).1.of_norm_bounded (fun _ => (norm_atom _ _).le)

theorem contraction (x : A M) : ‖synthesis x‖ ≤ ‖x‖ :=
  (tsum_of_norm_bounded (absolute x).1.hasSum (fun _ => (norm_atom _ _).le)).trans
    (absolute x).2

theorem continuous_synthesis : Continuous (synthesis (M := M)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h : synthesis (x-y) = synthesis x - synthesis y := by
    rw [synthesis,synthesis,synthesis,← (parts x).tsum_sub (parts y)]
    apply tsum_congr
    intro i
    change atom i (projection i (x-y)) = _
    rw [map_sub,atom,atom,atom,← Completion.coe_sub]
    simp [projection,sub_eq_add_neg]
  rw [dist_eq_norm,h.symm,dist_eq_norm,NNReal.coe_one,one_mul]
  exact contraction _

theorem reconstruct (x : A M) : HasSum (fun m => atom m (entry m x)) x := by
  have h : synthesis x = x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq continuous_synthesis continuous_id
    | ih x =>
      rw [synthesis,tsum_eq_sum (s := x.coeff.support)]
      · simp only [read,atom]
        change ∑ i ∈ x.coeff.support, (Completion.toComplL : Poly M →L[ℝ] A M)
          (single i (x.coeff i)) = _
        rw [← map_sum,expand]
        rfl
      · intro i hi
        simp [read,Finsupp.notMem_support_iff.mp hi,atom]
  have ht : HasSum (fun m => atom m (entry m x)) (synthesis x) := (parts x).hasSum
  rwa [h] at ht

end
end YMCS.AbsoluteSeries
