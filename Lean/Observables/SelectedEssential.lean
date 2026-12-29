import SelectedHigh

/-!
# Essential transfer spectrum for a selected probability support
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

open Elementary (upright clock_two)
variable {W₀ : ι → Plan 2} {label : Label} {τ₀ : ℝ} {b₀ : Period}

set_option maxHeartbeats 700000 in
lemma Model.small (a : Action ψ U₀) {K : h.keep q →L[ℂ] h.keep q} (b : IsCompactOperator K)
    {x : h.keep q} (c : CommonTime.excited (h.flow q) x) (d : 0 < ε) :
    ∃ n : ℕ, ‖K (h.spatial q a (Space.axis 0 n) x)‖ < ε := by
  have g := IsCompactOperator.isCompact_closure_image_closedBall (f:=K.toLinearMap) b ‖x‖
  obtain ⟨y,_,f,i,t⟩ := g.tendsto_subseq (x:=fun n : ℕ => K (h.spatial q a (Space.axis 0 n) x)) (fun n =>
    subset_closure ⟨h.spatial q a (Space.axis 0 n) x,by rw [Metric.mem_closedBall,dist_zero_right];exact (h.action q a).bound _ _,rfl⟩)
  have w := h.mixing a (γ₀:=fun n : ℕ => Space.axis 0 n)
    (Space.escaping_axis (by decide : (0:Axis) ≠ 2)) x (ContinuousLinearMap.adjoint K y)
  rw [Space.vac_null c,inner_zero_right] at w
  have o : ⟪y,y⟫_ℂ = 0 := tendsto_nhds_unique ((tendsto_const_nhds (x:=y)).inner t (𝕜:=ℂ))
    ((w.comp i.tendsto_atTop).congr fun n => ContinuousLinearMap.adjoint_inner_left _ _ _)
  rw [inner_self_eq_zero.mp o] at t
  obtain ⟨n,e⟩ := (t.norm.eventually (gt_mem_nhds (by rwa [norm_zero] : ‖(0:h.keep q)‖ < ε))).exists
  exact ⟨f n,e⟩

theorem Model.essential (i : 0 ≤ α) (j : α < 1) :
    Essential (h.flow q) t₀ α ↔ ∃ k, q k ≠ 0 ∧ h.S.Occurs k t₀ α := by
  rw [← h.spectrum]
  refine ⟨SpectralPair.Essential.approx,fun u K b ε d => ?_⟩
  obtain ⟨U,a⟩ := Space.action h.theory.products
  obtain ⟨x,e,m,k⟩ := SpectralPair.exciting i j u ε d
  obtain ⟨n,v⟩ := h.small a b e d
  let z := Space.axis 0 n
  refine ⟨h.spatial q a z x,(h.excited _).mpr
    (SpectralPair.translate h.scalar a h.theory ((h.excited _).mp e) _),
    (a.norm h.theory.products _ _).trans m,?_,v⟩
  change ‖SpectralPair.deviation F t₀ α (U z x.val)‖ < ε
  rw [SpectralPair.deviation,← a.time h.theory,← map_smul,← map_sub,a.norm h.theory.products]
  exact k

#print axioms Model.small
#print axioms Model.essential

end YMCS.Marked.InfiniteBox.Selected
