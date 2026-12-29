import HorizonSwap

/-!
# One common stationary limit uniformly in all directions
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

variable {Z₁ : ℂ}

lemma absolute_bound (h : Action φ U) (g : Theory l A φ)
    (a : Function.Injective P.pos) (d : Function.Injective D.pos)
    (b : Tail μ (corr l P D) k Z₁) (c : Tail μ (corr l D P) k Z₁) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ u, B ≤ |u k| →
      ‖corr l P D u-Z₁‖ ≤ C*exp (-μ*|u k|) := by
  obtain ⟨_,_,_,m,_,_,_,w⟩ := picture h g d a k
  obtain ⟨x,t,q,v⟩ := b
  obtain ⟨y,s,j,e⟩ := c
  let B := max 1 (max x (max y m))
  refine ⟨B,max t s,one_pos.trans_le (le_max_left _ _),q.trans (le_max_left _ _),?_⟩
  intro u z
  have l₀ := (le_max_right _ _).trans z
  rcases le_total 0 (u k) with p|p
  · rw [abs_of_nonneg p] at l₀ ⊢
    exact (v _ ((le_max_left _ _).trans l₀)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  rw [abs_of_nonpos p] at l₀ ⊢
  have f : max y m ≤ (-u) k := (le_max_right _ _).trans l₀
  have r := swap_corr l (w _ ((le_max_right _ _).trans f)).1
  rw [neg_neg] at r
  rw [← r]
  exact (e _ ((le_max_left _ _).trans f)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

def UniformTail (μ : ℝ) (f : Period → ℂ) (z : ℂ) :=
  ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ u, B ≤ ‖u‖ → ‖f u-z‖ ≤ C*exp (-μ*‖u‖)

lemma largest_axis (u : Period) (p : 0 < ‖u‖) : ∃ k, |u k| = ‖u‖ := by
  by_contra! h
  refine (lt_irrefl ‖u‖) ((pi_norm_lt_iff p).mpr fun k => ?_)
  exact (norm_le_pi_norm u k).lt_of_ne (by simpa only [Real.norm_eq_abs] using h k)

theorem uniform [CompleteSpace E] (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (v : 0 < μ) (q : Gap A μ) (a : Function.Injective P.pos) (d : Function.Injective D.pos) :
    ∃ z : ℂ, UniformTail μ (corr l P D) z := by
  obtain ⟨z,b⟩ := common_tail s h g v q a d
  obtain ⟨y,c⟩ := common_tail s h g v q d a
  obtain rfl := same_both h g v a d (b 0) (c 1)
  choose B C i j p using fun k => absolute_bound h g a d (b k) (c k)
  obtain ⟨x,m⟩ := (Set.finite_range B).bddAbove
  obtain ⟨y,n⟩ := (Set.finite_range C).bddAbove
  have f : 0 < x := (i 0).trans_le (m ⟨0,rfl⟩)
  refine ⟨z,x,y,f,(j 0).trans (n ⟨0,rfl⟩),?_⟩
  intro u e
  obtain ⟨k,t⟩ := largest_axis u (f.trans_le e)
  rw [← t] at e ⊢
  exact (p k u ((m ⟨k,rfl⟩).trans e)).trans
    (mul_le_mul_of_nonneg_right (n ⟨k,rfl⟩) (exp_pos _).le)

#print axioms absolute_bound
#print axioms largest_axis
#print axioms uniform

end YMCS.Marked.InfiniteBox.Space
