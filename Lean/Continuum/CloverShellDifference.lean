import CloverShellFirst
/-! Exact diagonal identity for every sufficiently fine mesh, with the fourth power of spacing explicit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}

lemma white_int {f : Tiles n → ℂ} (c : Continuous f) : Integrable f (white n) :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma eval_first (k : ℤ) (p : Label) (r : Mesh 1) :
    coordinate p (firstLaw k r) =
      (coordinate p (singleLaw (beta 1 r.a) k (0 : Site r.sides)) -
       coordinate p (singleLaw (beta 1 r.a) k (0 : Site (cube r.ref)))) / (r.a:ℂ)^4 := by
  have h (N : Shape) (x : Site N) : Integrable
      (fun W => singleLaw (beta 1 r.a) k x W * probe p W) (white 1) :=
    white_int ((law_cont _ _ _).mul (probe_cont p))
  simp only [coordinate,firstLaw,div_mul_eq_mul_div,sub_mul]
  rw [integral_div,integral_sub (h _ _) (h _ _)]

lemma scale (r : Mesh 1) : (beta 1 r.a:ℂ) / (r.a:ℂ)^3 = 4 / (r.a:ℂ)^4 := by
  have v : (r.a:ℂ) ≠ 0 := by exact_mod_cast r.pos.ne'
  unfold beta
  push_cast
  field_simp

theorem first_formula (k : ℤ) (h : L ∈ sizes) :
    ∀ᶠ r in approach thermalNode L,
      (firstReal k r : ℂ) = 4 * coordinate (diag 0) (firstLaw k r) := by
  filter_upwards [wide_eventually h,ref_wide L] with r e t
  rw [first_real]
  change (target (beta 1 r.a) k (diag 0) (0 : Site r.sides) -
    target (beta 1 r.a) k (diag 0) (0 : Site (cube r.ref))) / (r.a:ℂ)^3 = _
  rw [target_tile e,target_tile t,eval_first,← mul_sub,mul_div_right_comm,scale]
  ring

end YMCS.Marked.Shell
end
