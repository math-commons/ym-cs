import ParityDiffLaplace
/-!
# Stability of first-order agreement at zero transfer

Keep the value at zero for each fermion momentum separately.
The scaled defect is controlled before averaging over those momenta.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}
namespace Sample
variable {f g : Sample → ℕ → ℝ} {x y : Sample → ℝ} {d : ℕ}

structure Match (d : ℕ) (f : Sample → ℕ → ℝ) (x : Sample → ℝ) : Prop where
  value : Control span d f
  base : Control span d (fun i _ => x i)
  error : Control span d (fun i n => (f i n - x i) / i.scale)

lemma Match.fixed (a : Bounded (fun i _ => x i)) : Match d (fun i _ => x i) x := by
  refine ⟨.fixed a,.fixed a,?_⟩
  simp only [sub_self,zero_div]
  exact Control.zero _ _

lemma Match.const (r : ℝ) : Match d (fun _ _ => r) (fun _ => r) :=
  .fixed fun _ => ⟨|r|,abs_nonneg _,fun _ => le_rfl⟩

lemma Match.add (a : Match d f x) (b : Match d g y) :
    Match d (fun i n => f i n + g i n) (fun i => x i + y i) := by
  refine ⟨a.value.add b.value,a.base.add b.base,?_⟩
  simp only [add_sub_add_comm,add_div]
  exact a.error.add b.error

lemma Match.neg (a : Match d f x) :
    Match d (fun i n => -f i n) (fun i => -x i) := by
  refine ⟨a.value.neg,a.base.neg,?_⟩
  simpa only [neg_sub_neg,neg_sub,← neg_div] using a.error.neg

lemma Match.sub (a : Match d f x) (b : Match d g y) :
    Match d (fun i n => f i n - g i n) (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

lemma Match.mul (a : Match d f x) (b : Match d g y) :
    Match d (fun i n => f i n * g i n) (fun i => x i * y i) := by
  refine ⟨a.value.mul b.value,a.base.mul b.base,?_⟩
  have h : (fun i n => (f i n * g i n - x i * y i) / i.scale) =
      (fun i n => (f i n - x i) / i.scale * g i n + x i * ((g i n - y i) / i.scale)) := by
    funext i n; ring
  rw [h]
  exact (a.error.mul b.value).add (a.base.mul b.error)

lemma Match.sq (a : Match d f x) :
    Match d (fun i n => f i n ^ 2) (fun i => x i ^ 2) := by
  simpa only [pow_two] using a.mul a

lemma Match.half (a : Match d f x) :
    Match d (fun i n => f i n / 2) (fun i => x i / 2) := by
  simpa only [div_eq_mul_inv] using a.mul (.const (2:ℝ)⁻¹)

lemma Match.inv (a : Match d f x) (u : ∀ i n, 1 ≤ f i n) (v : ∀ i, 1 ≤ x i) :
    Match d (fun i n => (f i n)⁻¹) (fun i => (x i)⁻¹) := by
  have b {g : Sample → ℕ → ℝ} (h : ∀ i n, 1 ≤ g i n) :
      Bounded (fun i n => (g i n)⁻¹) := by
    intro n
    refine ⟨1,zero_le_one,fun i => ?_⟩
    dsimp only
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (h i n)))]
    exact inv_le_one_of_one_le₀ (h i n)
  have p (i n) := (zero_lt_one.trans_le (u i n)).ne'
  have q (i) := (zero_lt_one.trans_le (v i)).ne'
  have s := a.value.inv_nonzero (b u) p
  have t := a.base.inv_nonzero (b (fun i _ => v i)) (fun i _ => q i)
  refine ⟨s,t,?_⟩
  have e : (fun i n => ((f i n)⁻¹ - (x i)⁻¹) / i.scale) =
      (fun i n => -((f i n - x i) / i.scale) * (f i n)⁻¹ * (x i)⁻¹) := by
    funext i n
    field_simp [p,q,i.scale_pos.ne']
    ring
  rw [e]
  exact (a.error.neg.mul s).mul t

#print axioms Match.sub
#print axioms Match.mul
#print axioms Match.inv
end Sample
end YMCS.Curvature.Block.Wilson.Differences
end
