import FluxSplit

/-!
# Sums, mixtures and elementary faces
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Flux
open Torus Torus.Cells Torus.Prediction Finset
open scoped Classical
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
variable {M : Shape} {l : ℕ+} {τ β r c b D γ J : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F}
variable {x y : Site (fine l M)} {u v : Row M} {a a' b' : ℝ}
open Axial

lemma Split.nn (h : Split r x u a b) : 0 ≤ b := by
  obtain ⟨d,_,_,s,_⟩ := h
  exact (mass_pos _ _ _ d).trans s

lemma Split.mix (h : Split r x u a b) (g : Split r x v a b)
    {t : ℝ} (p : 0 ≤ t) (e : t ≤ 1) :
    Split r x ((1-t) • u + t • v) a b := by
  have w := (h.scale (1-t)).add (g.scale t)
  rw [abs_of_nonneg (sub_nonneg.mpr e),abs_of_nonneg p] at w
  exact w.mono (by linarith) (by linarith)

lemma many {I : Type} (s : Finset I) (f : I → Row M) (q : I → ℝ)
    (h : ∀ i ∈ s, Split r x (f i) 0 (q i)) :
    Split r x (∑ i ∈ s, f i) 0 (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simpa using blank r x
  | @insert i s e ih =>
    rw [sum_insert e,sum_insert e]
    simpa only [zero_add] using
      (h i (mem_insert_self ..)).add (ih fun j t => h j (mem_insert_of_mem t))

lemma uniform_sum {I : Type} (s : Finset I) (f : I → Row M)
    (h : ∀ i ∈ s, Split r x (f i) 0 b) :
    Split r x (∑ i ∈ s, f i) 0 (s.card*b) := by
  simpa only [sum_const,nsmul_eq_mul] using many s f (fun _ => b) h

lemma Split.times (h : Split r x u 0 b) {t : ℝ} (p : 0 ≤ t) :
    Split r x (t • u) 0 (t*b) := by
  simpa only [abs_of_nonneg p,mul_zero] using h.scale t

lemma atom (r : ℝ) (x : Site (fine l M)) (f : Face M) :
    Split r x (incidence f) 0 (Powers.penalty r l x (feet f)) := by
  refine ⟨0,Pi.single f 1,by simp,?_,?_,?_⟩
  · simp only [mass,Pi.zero_apply,abs_zero,mul_zero,sum_const_zero]
    exact (Real.exp_pos _).le
  · simp [carries,Pi.single_apply,apply_ite abs]
  simp [Pi.single_apply,ite_smul]

lemma Split.bound (h : Split r x u a b) (p : 0 ≤ r) :
    mass l r x u ≤ b * (1 + faceStart r) := by
  obtain ⟨d,w,_,s,j,m⟩ := h
  rw [m,mul_add,mul_one]
  refine (plus _ _ _).trans (add_le_add s ((mass_sum _ _).trans ?_))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right j (by unfold faceStart;positivity))
  rw [carries,sum_mul]
  exact sum_le_sum fun z _ => pushed p x _ _

#print axioms Split.nn
#print axioms Split.mix
#print axioms many
#print axioms uniform_sum
#print axioms Split.times
#print axioms atom
#print axioms Split.bound

end YMCS.Descent.Flux
