import LateEmpty

/-!
# Visible invariant directions detected by the reflected variance
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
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
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (Gap excited)

def Fades (l : ℕ) :=
  ∀ x : StateWord, Tendsto (fun n : ℕ =>
    fluctuation l (InfiniteBox.advance x n).data) atTop (𝓝 0)

lemma centered_advance (t : InfiniteBox.Theory l F ψ) (x : StateWord) (s : ℝ≥0) :
    InfiniteBox.removeMean ψ (InfiniteBox.advance x s) = F.T s (InfiniteBox.removeMean ψ x) := by
  rw [InfiniteBox.removeMean,InfiniteBox.removeMean,map_sub,map_smul,t.vacuum.2,← t.shifts.2,
    ← F.symm,t.vacuum.2]

lemma Fades.dies (w : Fades l) (t : InfiniteBox.Theory l F ψ) (x : StateWord) :
    Tendsto (fun n : ℕ => F.T n (InfiniteBox.removeMean ψ x)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have u := (w x).sqrt
  simp only [fluctuation_eq,t.variance_eq,centered_advance t,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] at u
  exact u

lemma Fades.unique (w : Fades l) (t : InfiniteBox.Theory l F ψ) :
    InfiniteBox.UniqueVacuum F ψ := by
  intro y j
  have a (x : StateWord) : ⟪y,InfiniteBox.removeMean ψ x⟫_ℂ = 0 := by
    have h := (tendsto_const_nhds (x:=y)).inner (w.dies t x) (𝕜:=ℂ)
    rw [inner_zero_right] at h
    exact tendsto_nhds_unique tendsto_const_nhds (h.congr fun (n : ℕ) => (F.symm n y _).symm.trans
      (by rw [j n]))
  refine ⟨⟪ψ empty,y⟫_ℂ,?_⟩
  apply ext_inner_right ℂ
  suffices innerSL ℂ (⟪ψ empty,y⟫_ℂ • ψ empty) = innerSL ℂ y from
    fun v => DFunLike.congr_fun this v
  apply ContinuousLinearMap.ext_on t.products.dense
  rintro _ ⟨x,rfl⟩
  have e := a x
  rw [InfiniteBox.removeMean,_root_.inner_sub_right,inner_smul_right] at e
  rw [innerSL_apply_apply,innerSL_apply_apply,inner_smul_left,inner_conj_symm,mul_comm]
  exact (sub_eq_zero.mp e).symm

#print axioms centered_advance
#print axioms Fades.dies
#print axioms Fades.unique

end YMCS.Marked.InfiniteBox.Cylinder
