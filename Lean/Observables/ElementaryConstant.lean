import ElementaryAlign

/-!
# If the six elementary differences vanish all separated correlations are position independent
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
variable {Q : Period → Period → Prop} {i₀ : Fin (n+1)} {P₀ : Plan (n+1)}
variable {V₀ W₀ : Locations (n+1)} {s₀ : ℝ}
variable {U : Locations m} {B : Finset (Fin m)} {t : ℝ}
open Function (update)

def perturb (V : Locations m) (t : ℝ) : Locations m :=
  fun i k => V i k + t*(i.val:ℝ)

lemma perturb_limit (V : Locations m) : Tendsto (perturb V) (𝓝[>] 0) (𝓝 V) := by
  have a : Continuous (perturb V) := by unfold perturb;fun_prop
  have u := (a.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  rwa [show perturb V 0 = V by funext i k;simp [perturb]] at u

lemma perturb_distinct (V : Locations m) : ∀ᶠ t in 𝓝[>] (0:ℝ), Distinct (perturb V t) := by
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, perturb V t i 2 = perturb V t j 2 → i=j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : V i 2 = V j 2
    · filter_upwards [self_mem_nhdsWithin] with t y h
      have p : 0 < t := y
      simp only [perturb,e,add_right_inj] at h
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ p.ne' h)
    have v (i) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (perturb_limit V) i) 2
    have d := ((v i).sub (v j)).eventually_ne (sub_ne_zero.mpr e)
    exact d.mono fun _ q z => (q (sub_eq_zero.mpr z)).elim
  exact w.mono fun _ y _ _ => y _ _

def Constant (l : ℕ) :=
  ∀ {m} (p : Fin m → Label) {V : Locations m}, Function.Injective V →
    plane l ⟨p,V⟩ = plane l ⟨p,row m⟩

theorem Quiet.constant (h : Quiet l) (s : Scalar l r) : Constant l := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  intro m p V x
  have w := (plane_continuous s p x).tendsto.comp (perturb_limit V)
  refine tendsto_nhds_unique w (tendsto_const_nhds.congr' ?_)
  exact (perturb_distinct V).mono fun _ u => (same_row s (h.free g s) (h.free_zero g s) p u).symm

theorem Constant.equal (h : Constant l) (p : Fin m → Label)
    (a : Function.Injective V) (b : Function.Injective W) :
    plane l ⟨p,V⟩ = plane l ⟨p,W⟩ :=
  (h p a).trans (h p b).symm

#print axioms perturb_limit
#print axioms perturb_distinct
#print axioms Quiet.constant
#print axioms Constant.equal

end YMCS.Marked.InfiniteBox.Elementary
