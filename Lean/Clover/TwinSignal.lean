import TwinCovariance
/-!
# All tensor coefficients of an arbitrary measurable projected field
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step
abbrev Tag (N : Shape) (n : ℕ) := Probe.Replica.Label N n
variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

def coeff (T : Field M → Field N) (I : Laws M) (b : Tag N n) : ℂ :=
  ∫ V, (tag b (T V):ℂ)*I.a V ∂prior M

def cost (n : ℕ) (T : Field M → Field N) (I : Laws M) := ∑ b : Tag N n, ‖coeff T I b‖^2

def pair (n : ℕ) (T : Field M → Field N) (I : Laws M) :=
  ∫ W, (∫ V, (overlap n (T V*(T W)⁻¹):ℂ)*I.a V ∂prior M) * conj (I.a W) ∂prior M

lemma cost_nn (n : ℕ) (T : Field M → Field N) (I : Laws M) : 0 ≤ cost n T I :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma unit (b : Tag N n) (V : Field N) : ‖(tag b V:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have z : tag b V ^ 2 ≤ 1 := (single_le_sum (f:=fun s => tag s V ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ b)).trans_eq (norm_tag n V)
  exact abs_le.mpr ⟨by nlinarith only [z],by nlinarith only [z]⟩

lemma int (e : Measurable T) (I : Laws M) (b : Tag N n) :
    Integrable (fun V => (tag b (T V):ℂ)*I.a V) (prior M) :=
  I.ia.bdd_mul ((Complex.continuous_ofReal.comp (tag_cont b)).measurable.comp e).aestronglyMeasurable
    (Eventually.of_forall fun _ => unit _ _)

lemma resolution_integral (e : Measurable T) (I : Laws M) (n : ℕ) (W : Field N) :
    (∫ V, (overlap n (T V*W⁻¹):ℂ)*I.a V ∂prior M) =
      ∑ b : Tag N n, coeff T I b * (tag b W:ℂ) := by
  have r (V : Field M) : (overlap n (T V*W⁻¹):ℂ)*I.a V =
      ∑ b : Tag N n, ((tag b (T V):ℂ)*I.a V)*(tag b W:ℂ) := by
    rw [resolution, Complex.ofReal_sum, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by rw [Complex.ofReal_mul,mul_right_comm]
  simp only [r]
  rw [integral_finsetSum _ (fun b _ => (int e I b).mul_const _)]
  simp only [integral_mul_const,coeff]

theorem square (e : Measurable T) (I : Laws M) (n : ℕ) :
    pair n T I = (cost n T I:ℂ) := by
  have a (b : Tag N n) : Integrable (fun W => conj ((tag b (T W):ℂ)*I.a W)) (prior M) :=
    (int e I b).mono (Complex.continuous_conj.comp_aestronglyMeasurable
      (int e I b).aestronglyMeasurable) (Eventually.of_forall fun W => by simp)
  have q (W : Field M) : (∑ b : Tag N n, coeff T I b * (tag b (T W):ℂ)) * conj (I.a W) =
      ∑ b : Tag N n, coeff T I b * conj ((tag b (T W):ℂ)*I.a W) := by
    rw [sum_mul]
    simp only [map_mul,Complex.conj_ofReal,mul_assoc]
  simp only [pair,resolution_integral e,q]
  rw [integral_finsetSum _ (fun b _ => (a b).const_mul _)]
  simp only [integral_const_mul,integral_conj,cost,Complex.ofReal_sum]
  refine sum_congr rfl fun b _ => ?_
  change coeff T I b * conj (coeff T I b) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

#print axioms square

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
