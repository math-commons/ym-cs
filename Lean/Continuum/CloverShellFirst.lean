import CloverShellFeature
/-! Both tori are represented on identical links, so the local subtraction is made at the density level. -/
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

lemma ref_wide (L : Period) :
    ∀ᶠ r : Mesh 1 in approach thermalNode L, Wide (cube r.ref) := by
  have u : Tendsto (fun r : Mesh 1 => r.a) (approach thermalNode L) (𝓝 0) :=
    (tendsto_comap_iff.mp tendsto_id).fst_nhds
  filter_upwards [u.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with r a i
  change r.a < 1/8 at a
  change 7 ≤ r.ref.val
  by_contra t
  have b : (r.ref.val:ℝ) ≤ 6 := by exact_mod_cast (show r.ref.val ≤ 6 by omega)
  nlinarith only [a,mul_le_mul_of_nonneg_left b r.pos.le,(abs_le.mp r.nearest).1,
    (abs_le.mp r.nearest).2]

def firstLaw (k : ℤ) (r : Mesh 1) (W : Tiles 1) :=
  (singleLaw (beta 1 r.a) k (0 : Site r.sides) W -
   singleLaw (beta 1 r.a) k (0 : Site (cube r.ref)) W) / (r.a:ℂ)^4

lemma first_cont (k : ℤ) (r : Mesh 1) : Continuous (firstLaw k r) :=
  ((law_cont _ _ _).sub (law_cont _ _ _)).div_const _

theorem first_mass (k : ℤ) (r : Mesh 1) : (∫ W, firstLaw k r W ∂white 1) = 0 := by
  let A := fun _ : Fin 1 => (0 : Site r.sides)
  let B := fun _ : Fin 1 => (0 : Site (cube r.ref))
  have j (M : Shape) (d : Fin 1 → Site M) :
      Integrable (tileLaw d (beta 1 r.a) k) (white 1) :=
    (law_cont _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show firstLaw k r = fun W => (tileLaw A (beta 1 r.a) k W -
    tileLaw B (beta 1 r.a) k W) / (r.a:ℂ)^4 from rfl,integral_div,integral_sub (j _ A) (j _ B),
    normalized _ (beta_pos r).le,normalized _ (beta_pos r).le,sub_self,zero_div]

end YMCS.Marked.Shell
end
