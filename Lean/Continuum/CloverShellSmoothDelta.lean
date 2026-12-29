import CloverShellSmoothPhysical
/-! Subtract the prescribed reference and divide by the true dimensional factor before taking finite differences. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {D₀ : ℝ} {jump : Mesh 1 → ℕ}

def responseAt (k : ℤ) (q : Mesh 1) (m b : ℕ) (p : Label) (s : ℕ) :=
  (meanAt (beta 1 q.a) k m b p s - center (beta 1 q.a) k q.ref p)/(q.a:ℂ)^3

lemma variation_const (c : ℂ) (d h s : ℕ) :
    variation d (fun _ => c) (h+1) s = 0 := by
  induction h generalizing s with
  | zero => simp [variation]
  | succ h ih => rw [variation,ih,ih,sub_zero]

lemma variation_div (d h s : ℕ) (f : ℕ → ℂ) (c : ℂ) :
    variation d (fun s => f s / c) h s = variation d f h s / c := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => simp only [variation,ih,sub_div]

lemma response_change (k : ℤ) (q : Mesh 1) (p : Label) (h d : ℕ) :
    ‖variation d (responseAt k q m b p) (h+1) s‖ * q.a^3 =
      ‖variation d (meanAt (beta 1 q.a) k m b p) (h+1) s‖ := by
  unfold responseAt
  rw [variation_div d (h+1) s (fun t =>
    meanAt (beta 1 q.a) k m b p t - center (beta 1 q.a) k q.ref p),
    variation_sub _ _ _ _ (fun _ => center _ _ _ _),variation_const,sub_zero,
    norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le,
    div_mul_cancel₀ _ (pow_pos q.pos _).ne']

theorem physical_change (l h : ℕ) (t : Reaches L jump D₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ p : Label,
      ‖variation (jump q) (responseAt l q (A.len q) (E.len q) p) (h+1) (S.len q)‖ ≤
        C*(q.a*jump q)^(h+1)/q.a^3 := by
  obtain ⟨C,c,v⟩ := arm_high S A E l (h+1) t
  refine ⟨C,c,?_⟩
  filter_upwards [v] with q u p
  rw [le_div_iff₀ (pow_pos q.pos _),response_change]
  exact u p

end Unpaired

end YMCS.Marked.Shell
end
