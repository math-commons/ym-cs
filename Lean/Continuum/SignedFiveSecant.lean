import SignedFiveAnchorCriterion
/-! A first-order difference estimate for a complex curve with two bounded derivatives. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

def Tangent (q : Mesh 1) (B : ℝ) (f g : ℝ → ℂ) :=
  ∀ b ∈ betaCell q, ∀ c ∈ betaCell q,
    ‖(f c-f b) - ((c-b:ℝ):ℂ)*g b‖ ≤ B * |c-b|^2

lemma lip_jet (a : BJet (betaCell q) D 2 K f)
    (e : ∀ b ∈ betaCell q, HasDerivAt f (g b) b) {b c : ℝ}
    (u₁ : b ∈ betaCell q) (v₁ : c ∈ betaCell q) :
    ‖g c-g b‖ ≤ K*D*D * |c-b| := by
  obtain ⟨_,u₂,d₁,_,v₂,d₂,p₀⟩ := a
  rw [(e c v₁).unique (d₁ c v₁),(e b u₁).unique (d₁ b u₁),← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h₀ => (d₂ t h₀).hasDerivWithinAt) p₀ (convex_Icc _ _) u₁ v₁

lemma secant_bound (a : BJet (betaCell q) D 2 K f) (v₁ : 0 ≤ K)
    (e : ∀ b ∈ betaCell q, HasDerivAt f (g b) b) : Tangent q (K*D*D) f g := by
  intro b u₁ c h₀
  have y := Set.uIcc_subset_Icc u₁ h₀
  have s₀ (t : ℝ) (h : t ∈ Set.uIcc b c) :
      HasDerivAt (fun x : ℝ => f x - (x:ℂ)*g b) (g t - g b) t := by
    have z := (e t (y h)).sub ((hasDerivAt_id' t).ofReal_comp.mul_const (g b))
    rw [Complex.ofReal_one,one_mul] at z
    exact z
  have p (t : ℝ) (h : t ∈ Set.uIcc b c) : ‖g t-g b‖ ≤ K*D*D*|c-b| := by
    refine (lip_jet a e u₁ (y h)).trans (mul_le_mul_of_nonneg_left ?_
      (by rw [mul_assoc]; exact mul_nonneg v₁ (mul_self_nonneg D)))
    rw [← Real.dist_eq,← Real.dist_eq,dist_comm t,dist_comm c]
    exact Real.dist_left_le_of_mem_uIcc h
  have z := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (s₀ t h).hasDerivWithinAt) p (convex_Icc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs,mul_assoc (K*D*D),← sq] at z
  refine le_trans (le_of_eq ?_) z
  rw [Complex.ofReal_sub]
  congr 1
  ring

end YMCS.Marked.Shell.LocalPhase
end
