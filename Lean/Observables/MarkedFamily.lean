import MarkedDual
import MarkedVector

/-!
# A finite Gram bound gives one coefficient vector for all readings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]
open scoped InnerProductSpace ENNReal
variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma family_norm (A : ι → E) (x : ι → ℂ) :
    ‖∑ i, x i • A i‖^2 =
      (∑ i, ∑ k, conj (x i)*x k*⟪A i,A k⟫_ℂ).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),RCLike.re_to_complex,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,mul_left_comm,mul_assoc]

def GramBound (A : D → E) (g : D → ℂ) (K : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (b : I → D) (x : I → ℂ),
    ‖∑ i, x i * g (b i)‖^2 ≤ K *
      (∑ i, ∑ k, conj (x i)*x k*⟪A (b i),A (b k)⟫_ℂ).re

lemma linear_bound {A : D → E} {g : D → ℂ} (h : GramBound A g K) (x : D →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ g x‖^2 ≤
      K*‖Finsupp.linearCombination ℂ A x‖^2 := by
  have t := h (fun i : x.support => i.val) (fun i => x i)
  rw [← family_norm (fun i : x.support => A i) (fun i => x i)] at t
  rw [Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum]
  simp only [smul_eq_mul]
  rw [← sum_attach x.support (fun i => x i * g i),← sum_attach x.support (fun i => x i • A i)]
  exact t

theorem GramBound.vector [CompleteSpace E] {A : D → E} {g : D → ℂ} (h : GramBound A g K) :
    ∃ y : E, ‖y‖^2 ≤ |K| ∧ ∀ i, ⟪y,A i⟫_ℂ = g i := by
  have w (x : D →₀ ℂ) : ‖Finsupp.linearCombination ℂ g x‖ ≤
      √|K| * ‖Finsupp.linearCombination ℂ A x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (abs_nonneg _)]
    exact (linear_bound h x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  obtain ⟨y,s,e⟩ := dual_reading A g (sqrt_nonneg _) w
  exact ⟨y,(pow_le_pow_left₀ (norm_nonneg _) s 2).trans_eq (sq_sqrt (abs_nonneg _)),e⟩

#print axioms family_norm
#print axioms linear_bound
#print axioms GramBound.vector

end YMCS.Marked.InfiniteBox.Cylinder
