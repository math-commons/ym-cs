import CrossingTail

/-!
# A uniform truncation error for both arguments of the mixed entry
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Crossing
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

variable {k j : ℕ → ℕ}

lemma truncate (p : Scalar l r) (x y : StateWord) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ s a b : ℕ, s ≤ a → a ≤ n → s ≤ b → b ≤ n →
        ‖readAt l x y n a b - readAt l x y n s s‖ ≤ f s := by
  obtain ⟨B,f,c,hX,z⟩ := stable p x
  obtain ⟨C,g,d,hY,w⟩ := stable p y
  have e := (hX.const_mul C).add (hY.mul_const B)
  rw [mul_zero,zero_mul,add_zero] at e
  refine ⟨_,e,?_⟩
  filter_upwards [z,w,paths l x y] with n t r h
  obtain ⟨u,v,hu,hv,m⟩ := h
  obtain ⟨x₁,x₂⟩ := t u hu
  obtain ⟨y₁,y₂⟩ := r v hv
  intro s a b i A j D
  rw [← m _ A _ D,← m _ (i.trans A) _ (j.trans D)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (⟪v b,u s⟫_ℂ) _).trans ?_
  rw [← _root_.inner_sub_right,← _root_.inner_sub_left]
  exact add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul (y₂ _ D) (x₁ _ _ i A) (norm_nonneg _) d))
    ((norm_inner_le_norm _ _).trans (mul_le_mul (y₁ _ _ j D) (x₂ _ (i.trans A))
      (norm_nonneg _) ((norm_nonneg _).trans (y₁ _ _ j D))))

lemma diagonal {f : ℕ → ℝ} {b : ℕ → ℕ → ℂ} {v g : ℕ → ℂ} {α : ℂ}
    (h : Tendsto f atTop (𝓝 0)) (w : ∀ s, Tendsto (fun n => b n s) atTop (𝓝 (g s)))
    (t : Tendsto g atTop (𝓝 α)) (u : ∀ s, ∀ᶠ n in atTop, ‖v n-b n s‖ ≤ f s) :
    Tendsto v atTop (𝓝 α) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨s,a,d⟩ := ((h.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).and
    (Metric.tendsto_nhds.mp t (ε/3) (by positivity))).exists
  filter_upwards [u s,Metric.tendsto_nhds.mp (w s) (ε/3) (by positivity)] with n m p
  rw [← dist_eq_norm] at m
  exact (dist_triangle _ (b n s) _).trans_lt (by linarith only [a,d,m,p,dist_triangle (b n s) (g s) α])

#print axioms truncate
#print axioms diagonal

end YMCS.Marked.InfiniteBox.Crossing
