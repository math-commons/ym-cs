import Compression

/-! Descent of the free four-dimensional kernel to the original compact
three-dimensional branch. The only external inputs are checked Lean theorems
from the OpenAI November 4 free kernels and the YMCS verification project. -/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers

open YM.Next.Free (Train Flight pink heart_inverse)
open YM.Next.Free.YMCSComparison (physical_face_rows wilson_seed)
open YM.Bloch (installed)
open YM.RG (KernelChoices)
variable {β τ : ℝ} {k : KernelChoices}

def fly (o : Odd l.val) (hl : 3 ≤ l.val) (v : Train 4) : Flight 4 4 :=
  ⟨l,o,hl,le_rfl,le_rfl,by decide,v⟩

lemma history {C : Schur.Cov M} {F : Torus.Field M → ℝ} {m : ℕ}
    (ht : 0 < τ) (pen : k.penalty = τ⁻¹) (o : Odd l.val) (hl : 3 ≤ l.val)
    (s : Assembly.Inputs.Stage l τ m M β C F) :
    0 < β ∧ Schur.Positive C ∧
    ∃ v : Train 4, ∀ {n : ℕ+} (h : Fits M n), Compares h β C ((pink k.penalty v).acts n) := by
  induction s with
  | start M p =>
    refine ⟨p,Schur.wilson_pos _,Train.top 4,?_⟩
    intro n h
    rw [wilson_seed _ k.penalty_pos]
    exact initial h p
  | @step M β C F m old B ok ih =>
    obtain ⟨hb,hc,v,p⟩ := ih
    let P := fly o hl v
    refine ⟨by positivity,Schur.pos_step ht hc,P.land,?_⟩
    intro n h
    have t := (P.tangent k (le_refl 4) (c := n) (f := n*l) rfl).1
    have hs := (heart_inverse _ k.penalty_pos (le_refl 4) v (n*l)).2.1
    exact transfer (P := P) (k := k) (h := h) hb ht hc pen (p (bigger l h)) t hs

lemma actual_evaluates {C : Schur.Cov (fine l M)}
    {F : Torus.Field (fine l M) → ℝ} {m : ℕ}
    (ht : 0 < τ) (pen : k.penalty = τ⁻¹) (o : Odd l.val) (hl : 3 ≤ l.val)
    (s : Assembly.Inputs.Stage l τ m (fine l M) β C F)
    (B : Branch l M β τ F) (h : Fits M n) :
    ∃ v : Train 4, Evaluates h
      (installed (ratio n l) ((fly o hl v).duo k.penalty).A0) B := by
  obtain ⟨hb,hc,v,p⟩ := history ht pen o hl s
  let P := fly o hl v
  have t := (P.tangent k (le_refl 4) (c := n) (f := n*l) rfl).1
  have hs := (heart_inverse _ k.penalty_pos (le_refl 4) v (n*l)).2.1
  refine ⟨v,?_⟩
  intro i w
  exact identifies (P := P) (k := k) (h := h) hb ht hc pen (p (bigger l h)) t hs
    (basis_real i w) (Axial.actual B (Assembly.Inputs.solved s) i ht (assemble M (Pi.single w 1)))

lemma common (M : Shape) : ∃ n : ℕ+, Fits M n := by
  refine ⟨⟨∏ i, (M i).val, prod_pos (fun i _ => (M i).property)⟩,?_⟩
  exact fun i => dvd_prod_of_mem (fun i => (M i).val) (mem_univ i)

/-- Uniform in dilation as well as in all rectangular periods, depths and
admissible compact branches. The rate is one third the 4D rate. -/
theorem four_G (ht : 0 < τ) :
    ∃ μ D : ℝ, 0 < μ ∧ 0 < D ∧ ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → FaceTest l τ μ D := by
  let k : KernelChoices := ⟨τ⁻¹,1,1,1,inv_pos.mpr ht,one_pos,one_pos,one_pos⟩
  obtain ⟨μ,D,hm,hd,b⟩ := physical_face_rows k
  refine ⟨μ/3,D,by positivity,hd,?_⟩
  intro l o hl m M β C F s B
  obtain ⟨n,h⟩ := common M
  obtain ⟨v,ea⟩ := actual_evaluates (k := k) ht rfl o hl s B h
  have g := b (fly o hl v) (c := n) (f := n*l) rfl
  exact to_extension B ea g.2.1 g.2.2 hm.le hd.le

open Continuation

theorem two_remaining (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      VacuumDensity.Uniform l τ 3 → VacuumDensity.Uniform l τ 4 →
      ∀ level : ℤ, SignedIteration l τ level := by
  obtain ⟨μ,D,hm,hd,p⟩ := four_G ht
  obtain ⟨L,g⟩ := depth_independent ht hd.le
  exact ⟨L,fun l o hl e => g l e ⟨μ,hm,p l o hl⟩⟩

end YMCS.Descent
