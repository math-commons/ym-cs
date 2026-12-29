import TimeDomination

/-!
# Common difference coefficients and their action on each heat weight
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

def step (a : ℝ) (F : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => F
  | j+1 => down a (step a F j)

lemma diffs_step (A : ι → ℝ) (B : ι → ℕ → ℝ) (j : ℕ) (i : ι) :
    diffs A B j i = step (A i) (B i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [diffs,delta,ih,step]

def Scheme (c : I → ℝ) (s : I → ℕ) (a : ℝ) (j : ℕ) :=
  ∀ F : ℕ → ℝ, ∀ m, step a F j m = ∑ i, c i * F (m+s i)

theorem scheme (a : ℝ) (j : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (s : I → ℕ), Scheme c s a j := by
  induction j with
  | zero => exact ⟨Unit,inferInstance,fun _ => 1,fun _ => 0,by simp [Scheme,step]⟩
  | succ j ih =>
    obtain ⟨I,f,c,s,e⟩ := ih
    refine ⟨I ⊕ I,inferInstance,Sum.elim (fun i => c i / a) (fun i => -c i / a),
      Sum.elim s (fun i => 1+s i),fun F m => ?_⟩
    rw [step,down,e F m,e F (m+1),Fintype.sum_sum_type,sub_div,Finset.sum_div,Finset.sum_div,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Sum.elim_inl,Sum.elim_inr,add_assoc]
    ring

lemma geometric (a x : ℝ) (j m : ℕ) :
    step a (fun k => x^k) j m = ((1-x)/a)^j*x^m := by
  induction j generalizing m with
  | zero => simp [step]
  | succ j ih =>
    rw [step,down,ih,ih,pow_succ _ j,pow_succ x]
    ring

lemma Scheme.nn (h : Scheme c s a j) (p : 0 < a) (b : 0 ≤ x) (u : x ≤ 1) (m : ℕ) :
    0 ≤ ∑ i, c i * x^(m+s i) := by
  rw [← h (fun k => x^k) m,geometric]
  exact mul_nonneg (pow_nonneg (div_nonneg (sub_nonneg.mpr u) p.le) _) (pow_nonneg b _)

#print axioms diffs_step
#print axioms scheme
#print axioms geometric
#print axioms Scheme.nn

end YMCS.Marked.Stress.Time
