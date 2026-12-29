import HorizonMixing

/-!
# Every nonstationary spatial orbit has infinite-dimensional span
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

variable [CompleteSpace E]
variable {J : Submodule ℂ E}

lemma strong_subseq (s : Scalar l r) (h : Action φ U) (g : Theory l A φ) (p : k ≠ 2)
    {α₀ : ℕ → ℕ} (i : StrictMono α₀)
    (v : Tendsto (fun n => U (axis k (α₀ n)) w₁) atTop (𝓝 w₂)) :
    invariant A w₁ := by
  have a : w₂ = vacuumPart A w₁ := by
    apply ext_inner_left ℂ
    intro x
    exact tendsto_nhds_unique ((tendsto_const_nhds (x:=x)).inner v (𝕜:=ℂ))
      ((mixing s h g (γ:=fun n : ℕ => axis k n) (escaping_axis p) w₁ x).comp i.tendsto_atTop)
  have y := (tendsto_iff_norm_sub_tendsto_zero.mp v).congr
    (f₂:=fun _ => ‖w₁-vacuumPart A w₁‖) fun n => by
      rw [a,← h.norm g.products (axis k (α₀ n)) (w₁-vacuumPart A w₁),map_sub,
        stationary s h g _ (vac_fixed A w₁)]
  exact (vac_proj A _).mp (sub_eq_zero.mp
    (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds y))).symm

theorem finite_orbit (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (p : k ≠ 2) [FiniteDimensional ℂ J] (x : E) (e : ∀ n : ℕ, U (axis k n) x ∈ J) :
    invariant A x := by
  obtain ⟨_,_,i,t⟩ := subseq h g.products x k e
  exact strong_subseq s h g p i t

theorem eigen_infinite (s : Scalar l r) (g : Theory l A φ) (t : ℝ≥0)
    {c : ℂ} (d : c ≠ 1) (x : E) (b : x ≠ 0) (e : A.T t x = c • x) :
    ¬ FiniteDimensional ℂ (Module.End.eigenspace (A.T t).toLinearMap c) := by
  intro j
  obtain ⟨U,h⟩ := action g.products
  have p : invariant A x := by
    apply finite_orbit (J:=Module.End.eigenspace (A.T t).toLinearMap c) s h g
      (by decide : (0:Axis) ≠ 2) x
    intro n
    rw [Module.End.mem_eigenspace_iff]
    change A.T t (U _ x) = _
    rw [← h.time g,e,map_smul]
  rw [p t] at e
  exact d (smul_left_injective ℂ b (e.symm.trans (one_smul ℂ x).symm))

#print axioms strong_subseq
#print axioms finite_orbit
#print axioms eigen_infinite

end YMCS.Marked.InfiniteBox.Space
