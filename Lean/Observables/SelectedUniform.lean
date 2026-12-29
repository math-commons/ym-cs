import TightFusion

/-!
# Uniform control of the reflected representation over the whole probability simplex
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Selected
open Cylinder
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

open Space (vacuumPart)
open Multiples (Sectors Represents cardPair profile)
variable {S : Cylinder.Base} {ρ₀ : Option ℝ} {τ : ι → Option ℝ}
variable {χ : StateWord → ℂ} {R₀ : E →L[ℂ] E →L[ℂ] E}

variable [CompleteSpace E]
open Choice (Probability character mixture reflection)
open CommonTime (Gap excited Active)

variable {D₀ : E →ₗ[ℂ] ℂ} {S₀ : Sectors F ψ R₀ n} {j : Fin n}

variable {q : Fin n → ℝ} {u₀ v₀ : Fin n → ℂ} {x₀ y₀ : E} {t₀ : ℝ≥0}

variable (h : Model l r n F ψ R₀)

open SpectralPair (deviation Essential)
variable {α : ℝ}

open Space (travel flat Action)
variable {U₀ : Period → E →L[ℂ] E} {γ₀ : ι → Period}

open FiniteRead.Fusion (normalPair Aligned High)
open FiniteRead.Fusion.Free (Span FreeLocal)
open FiniteRead.Fusion.Strong (word fusion)
variable {G₀ : ι → Plan m} {D₁ : ι → ℝ} {c₁ : Span} {ξ : ℂ} {q₁ : ι → Fin n → ℝ}

lemma Model.coef_bound (a : Probability q) (i : Fin n) : ‖h.coef q i‖ ≤ √(r:ℝ) := by
  have k : 0 < (r:ℝ) := by
    obtain ⟨_,_,_,_,_,p,b,_⟩ := h.scalar
    exact Nat.cast_pos.mpr (p.trans_le b)
  have j := (div_le_iff₀ k).mp (h.S.ceiling h.scalar h.theory h.rep i)
  have w := (single_le_sum (fun i _ => a.1 i) (mem_univ i)).trans_eq a.2
  rw [Model.coef,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply sqrt_le_sqrt
  rw [div_le_iff₀ (h.S.weight_pos i),mul_comm]
  exact w.trans j

lemma Model.bounded (a : Probability q) (x : E) :
    ‖h.prepare q x‖ ≤ √(r:ℝ)*‖x‖ := by
  change ‖(h.prepare q x).val‖ ≤ _
  apply h.combine (Real.sqrt_nonneg _)
  intro i
  rw [h.project,norm_smul]
  exact mul_le_mul_of_nonneg_right (h.coef_bound a i) (norm_nonneg _)

lemma Model.offset (a : Probability q) (x : StateWord) (c z : ℂ) :
    ‖c * Choice.mixture h.S q x - z‖ ≤ √(r:ℝ) * ‖c • ψ x - z • ψ empty‖ := by
  have k := h.bounded a (c • ψ x - z • ψ empty)
  apply le_trans _ k
  rw [map_sub,map_smul,map_smul]
  have b := norm_inner_le_norm (𝕜:=ℂ) (h.words q empty)
    (c • h.words q x - z • h.words q empty)
  rw [_root_.inner_sub_right,inner_smul_right,inner_smul_right,
    h.mean a,h.mean a,h.normalized a,mul_one,(h.vacuum a).1,one_mul] at b
  exact b

theorem Model.uniform_fusion (a : ∀ i, Probability (q₁ i)) (v : FreeLocal J l c₁ G₀ D₁ ξ) :
    Tendsto (fun i => (D₁ i:ℂ) * Choice.mixture h.S (q₁ i) (word (G₀ i))) J (𝓝 ξ) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have z := (tendsto_iff_norm_sub_tendsto_zero.mp
    (fusion v h.scalar h.theory)).const_mul (√(r:ℝ))
  rw [mul_zero] at z
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => h.offset (a i) _ _ _) z

#print axioms Model.coef_bound
#print axioms Model.bounded
#print axioms Model.offset
#print axioms Model.uniform_fusion

end YMCS.Marked.InfiniteBox.Selected
