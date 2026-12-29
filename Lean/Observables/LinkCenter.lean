import LinkPullback

/-!
# Weighted centering with independent additive shifts in a signed law
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.Torus.Vacuum.Slice YMCS.Torus.Prediction Angular
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos, kernel → noiseKernel
open ProbabilityTheory
open scoped ENNReal
variable {f g : Field M → ℂ} {U : Field (Cells.fine l M)}

open YMCS.Ward.Path
variable {δ : ℝ}

open YMCS.MarkedIntegral (Bounded)
variable {φ ψ : Fin n → Field M → ℂ}


lemma bounded_scalar (M : Shape) (z : ℂ) : Bounded (fun _ : Field M => z) :=
  ⟨measurable_const,‖z‖,norm_nonneg _,fun _ => le_rfl⟩

lemma bounded_diff (a : Bounded f) (b : Bounded g) : Bounded (fun U => f U - g U) := by
  obtain ⟨C,h,v⟩ := a.bound
  obtain ⟨D,i,w⟩ := b.bound
  exact ⟨a.meas.sub b.meas,C+D,add_nonneg h i,fun U =>
    (norm_sub_le _ _).trans (add_le_add (v U) (w U))⟩

lemma bounded_all {ι : Type} {f : ι → Field M → ℂ} (a : ∀ i, Bounded (f i))
    (T : Finset ι) : Bounded (fun U => ∏ i ∈ T, f i U) := by
  induction T using Finset.induction_on with
  | empty => simp only [prod_empty]; exact bounded_scalar _ _
  | @insert i T p ih =>
    simp only [prod_insert p]
    exact MarkedIntegral.product (a i) ih

lemma bounded_int (I : Laws M) (a : Bounded f) :
    Integrable (fun U => f U * I.a U) (Torus.prior M) := by
  simpa only [mul_comm] using MarkedIntegral.times I.ia a

lemma read_sub (I : Laws M) (a : Bounded f) (b : Bounded g) :
    I.normalizedProbe (fun U => f U-g U) = I.normalizedProbe f - I.normalizedProbe g := by
  simp only [Laws.normalizedProbe,Laws.probe,sub_mul,
    integral_sub (bounded_int I a) (bounded_int I b),sub_div]

lemma read_const (q : I.trace ≠ 0) (z : ℂ) : I.normalizedProbe (fun _ => z) = z := by
  rw [Laws.normalizedProbe,Laws.probe,integral_const_mul]
  exact mul_div_cancel_right₀ _ q

lemma read_scale (I : Laws M) (z : ℂ) (f : Field M → ℂ) :
    I.normalizedProbe (fun U => z*f U) = z * I.normalizedProbe f := by
  simp only [Laws.normalizedProbe,Laws.probe,mul_assoc,integral_const_mul,mul_div_assoc]

lemma read_sum {ι : Type} (I : Laws M) (T : Finset ι) {f : ι → Field M → ℂ}
    (a : ∀ i, Bounded (f i)) :
    I.normalizedProbe (fun U => ∑ i ∈ T, f i U) = ∑ i ∈ T, I.normalizedProbe (f i) := by
  simp only [Laws.normalizedProbe,Laws.probe,Finset.sum_mul,
    integral_finsetSum _ (fun i _ => bounded_int I (a i)),Finset.sum_div]

def centeredAt (I : Laws M) (f : Field M → ℂ) (U : Field M) := f U - I.normalizedProbe f

def raw (I : Laws M) (φ : Fin n → Field M → ℂ) (T : Finset (Fin n)) :=
  I.normalizedProbe (fun U => ∏ i ∈ T, φ i U)

lemma expand_raw (I : Laws M) (a : ∀ i, Bounded (φ i)) (T : Finset (Fin n)) :
    raw I (fun i => centeredAt I (φ i)) T = ∑ R ∈ T.powerset,
      (∏ i ∈ T \ R, -I.normalizedProbe (φ i)) * raw I φ R := by
  let w (R : Finset (Fin n)) := ∏ i ∈ T \ R, -I.normalizedProbe (φ i)
  have v (R : Finset (Fin n)) := MarkedIntegral.product
    (bounded_scalar M (w R)) (bounded_all a R)
  unfold raw
  simp only [← read_scale]
  rw [← read_sum I T.powerset v]
  congr 1
  funext U
  rw [show (∏ i ∈ T, centeredAt I (φ i) U) = ∏ i ∈ T, (φ i U + -I.normalizedProbe (φ i)) by
    simp only [centeredAt,sub_eq_add_neg],prod_add]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def shifted (φ : Fin n → Field M → ℂ) (z : Fin n → ℂ) (i : Fin n) (U : Field M) :=
  φ i U - z i

lemma weighted_center (I : Laws M) (a : ∀ i, Bounded (φ i))
    {w : Fin n → ℝ} (p : ∀ i, 0 ≤ w i)
    (e : ∀ T, ‖raw I φ T‖ ≤ ∏ i ∈ T, w i) (T : Finset (Fin n)) :
    ‖raw I (fun i => centeredAt I (φ i)) T‖ ≤ 2^T.card * ∏ i ∈ T, w i := by
  rw [expand_raw I a T]
  refine (norm_sum_le _ _).trans (le_trans
    (b:=∑ _ ∈ T.powerset, ∏ i ∈ T, w i) (sum_le_sum ?_) ?_)
  · intro R v
    have r := mem_powerset.mp v
    rw [norm_mul,norm_prod,← prod_sdiff r]
    apply mul_le_mul _ (e _) (norm_nonneg _) (prod_nonneg fun i _ => p i)
    refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    simpa only [norm_neg,raw,prod_singleton] using e {i}
  simp

theorem shifted_center (t : I.trace ≠ 0) (a : ∀ i, Bounded (φ i))
    {w : Fin n → ℝ} (p : ∀ i, 0 ≤ w i) {z : Fin n → ℂ}
    (e : ∀ T, ‖raw I (shifted φ z) T‖ ≤ ∏ i ∈ T, w i) :
    ‖raw I (fun i => centeredAt I (φ i)) univ‖ ≤ 2^n * ∏ i, w i := by
  have b (i) : Bounded (shifted φ z i) := bounded_diff (a i) (bounded_scalar _ _)
  have v (i) : centeredAt I (shifted φ z i) = centeredAt I (φ i) := by
    funext U
    rw [centeredAt,centeredAt]
    unfold shifted
    rw [read_sub I (a i) (bounded_scalar _ _),read_const t,sub_sub_sub_cancel_right]
  simpa only [v,card_univ,Fintype.card_fin] using weighted_center I b p e univ

#print axioms bounded_scalar
#print axioms bounded_diff
#print axioms bounded_all
#print axioms bounded_int
#print axioms read_sub
#print axioms read_const
#print axioms read_scale
#print axioms read_sum
#print axioms expand_raw
#print axioms weighted_center
#print axioms shifted_center

end YMCS.Marked.XJ.Match.Compatible
