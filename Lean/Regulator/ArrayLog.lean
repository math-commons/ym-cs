import Counters
import OrderedExp

/-!
Apply the one-index deletion estimate to the finite coefficient arrays.
The weight may depend on the entire counter record. All constants in the
bound are independent of the number and capacity of the counters.
-/

open Finset MeasureTheory NormedSpace
open YMCS.Coefficients YMCS.Counters YMCS.OrderedExp YMCS.Owner
open scoped Ring Classical

namespace YMCS.ArrayLog
noncomputable section

def series {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] (z : R) :=
  ∑' n : ℕ, ((-1 : ℝ)^n / (n+1 : ℝ)) • z^(n+1)

theorem absolute {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] {z : R} {s : ℝ}
    (h : Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)))
    (bound : ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ s) :
    ‖series z‖ ≤ s := by
  apply le_trans (tsum_of_norm_bounded h.hasSum _) bound
  intro n
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_of_nonneg (show 0 ≤ (n : ℝ)+1 by positivity)]
  exact le_of_eq (by ring)

variable {ι α E K : Type*} [MeasurableSpace E] [Fintype K]
    {d : ℕ} [Weight (K → Counter d)]

local instance meas (M : Type*) [AddCommMonoid M] [Fintype M] [Weight M] :
    MeasurableSpace (AddMonoidAlgebra ℂ M) := borel _
local instance borelSpace (M : Type*) [AddCommMonoid M] [Fintype M] [Weight M] :
    BorelSpace (AddMonoidAlgebra ℂ M) := ⟨rfl⟩

theorem coefficients [DecidableEq K] [Countable (ι × Word α)]
    (D : Lists ι (ι × Word α) E (AddMonoidAlgebra ℂ (K → Counter d)))
    (μ : Measure (ι → E)) [IsProbabilityMeasure μ] (h : Form D)
    (ind : Lists.Independent μ) (e0 : E)
    {s : ℝ} (small : ∀ L, D.Small μ L s)
    {A : Finset ι} {x : ι} (hx : x ∈ A)
    (T : Finset (K → ℕ)) (capacity : ∀ m ∈ T, ∀ i, m i < d) :
    let I := ∫ X, exp (exponent h A X) ∂μ
    let J := ∫ X, exp (exponent h (A.erase x) X) ∂μ
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧
      ∑ m ∈ T, Weight.w (record d m) * ‖(series z).coeff (record d m)‖ ≤ s^2 := by
  obtain ⟨a,b,c,e⟩ := exponential_log μ h ind e0 small hx
  exact ⟨a,b,(selected T capacity _).trans (absolute c e)⟩

/-- Finite label sets and one common capacity suffice for any finite
choice of monomials in an arbitrary family of independent parameters. -/
theorem finite_labels {Γ : Type*} (T : Finset (Γ →₀ ℕ)) :
    ∃ (S : Finset Γ) (d : ℕ),
      Set.InjOn (fun f : Γ →₀ ℕ => fun i : S => f i) T ∧
      (∀ f ∈ T, ∀ i : S, f i < d) ∧
      (∀ f ∈ T, ∀ i ∉ S, f i = 0) := by
  let S := T.biUnion Finsupp.support
  let D := T.sup fun f => S.sup (fun i => f i)
  have zero : ∀ f ∈ T, ∀ i ∉ S, f i = 0 := by
    intro f hf i hi
    by_contra hn
    exact hi (mem_biUnion.mpr ⟨f,hf,Finsupp.mem_support_iff.mpr hn⟩)
  refine ⟨S, D+1, ?_, ?_, zero⟩
  · intro f hf g hg eq
    ext i
    by_cases h : i ∈ S
    · exact congrFun eq ⟨i,h⟩
    · rw [zero f hf i h, zero g hg i h]
  · intro f hf i
    exact Nat.lt_succ_of_le ((le_sup (f := fun i => f i) i.property).trans
      (le_sup (f := fun f => S.sup (fun i => f i)) hf))

/-- Coefficients c include multiplicative occurrence weights. For each
finite alphabet use just the coefficients in its unsaturated bins.
No consistency or bound on the contents of individual overflow bins
is needed beyond the given total norm bound. -/
theorem exhaust {Γ : Type*} (c : (Γ →₀ ℕ) → ℂ) (b : (Γ →₀ ℕ) → ℝ)
    (hb : ∀ f, 0 ≤ b f) {C : ℝ}
    (finite : ∀ (S : Finset Γ) (d : ℕ),
      ∃ (_w : Weight (S → Counter d)) (x : AddMonoidAlgebra ℂ (S → Counter d)),
        ‖x‖ ≤ C ∧ ∀ f : Γ →₀ ℕ, (∀ i ∉ S, f i = 0) → (∀ i : S, f i < d) →
          b f * ‖c f‖ ≤ Weight.w (record d (fun i : S => f i)) *
            ‖x.coeff (record d (fun i : S => f i))‖) :
    Summable (fun f => b f * ‖c f‖) ∧ ∑' f, b f * ‖c f‖ ≤ C := by
  have all (T : Finset (Γ →₀ ℕ)) : ∑ f ∈ T, b f * ‖c f‖ ≤ C := by
    obtain ⟨S,d,inj,hd,hz⟩ := finite_labels T
    obtain ⟨w,x,bound,match'⟩ := finite S d
    letI := w
    let p (f : Γ →₀ ℕ) := fun i : S => f i
    have hsmall : ∀ m ∈ T.image p, ∀ i, m i < d := by
      intro m hm
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hm
      exact hd f hf
    have hs := (selected (T.image p) hsmall x).trans bound
    rw [sum_image inj] at hs
    exact (sum_le_sum (fun f hf => match' f (hz f hf) (hd f hf))).trans hs
  have nn : 0 ≤ fun f => b f * ‖c f‖ := fun f => mul_nonneg (hb f) (norm_nonneg _)
  exact ⟨summable_of_sum_le nn all, Real.tsum_le_of_sum_le nn all⟩

end
end YMCS.ArrayLog
