import MultiplePositive

/-!
# Weak convergence of a distant product to the stationary action
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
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

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}

omit [CompleteSpace E] in
lemma empty_far (g : Theory l A φ) (v : Packet) :
    ∀ᶠ L in atTop, run φ (far L rightUnit v) = run φ v := by
  induction v with
  | plus _ _ i j =>
    filter_upwards [i,j] with L h e
    rw [far_plus_right,h,e,run]
  | weight _ _ i =>
    filter_upwards [i] with L h
    rw [far_scale_right,h,run]
  | atom w =>
    filter_upwards [merge_rel empty w] with L h
    refine reorder g (x:=merge empty w L) (y:=w) (h.trans ?_)
    refine ⟨finCongr (zero_add w.count),?_,?_⟩
    all_goals
      intro j
      induction j using Fin.addCases with
      | left j => exact Fin.elim0 j
      | right j =>
        simp only [Space.joined,Fin.append_right]
        exact congrArg _ (Fin.ext (Nat.zero_add j.val).symm)

omit [CompleteSpace E] in
lemma dense_test (g : Theory l A φ) {f : ℝ → E} {z : E}
    (h : Tendsto (fun L => ‖f L‖) atTop (𝓝 C))
    (b : ∀ u, Tendsto (fun L => ⟪run φ u,f L⟫_ℂ) atTop (𝓝 ⟪run φ u,z⟫_ℂ)) (x : E) :
    Tendsto (fun L => ⟪x,f L⟫_ℂ) atTop (𝓝 ⟪x,z⟫_ℂ) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  let D := |C|+1+‖z‖
  have o : 0 < D := by unfold D; positivity
  obtain ⟨_,⟨u,rfl⟩,v⟩ := Metric.mem_closure_iff.mp (run_dense g x)
    (ε/2/D) (by positivity)
  rw [dist_eq_norm] at v
  filter_upwards [h.eventually (gt_mem_nhds ((le_abs_self C).trans_lt (lt_add_one _))),
    Metric.tendsto_nhds.mp (b u) _ (half_pos e)] with L a d
  rw [dist_eq_norm] at d ⊢
  have r := (norm_inner_le_norm (x-run φ u) (f L-z) (𝕜:=ℂ)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add_left a.le ‖z‖)) (norm_nonneg _))
  have t := (norm_add_le ⟪x-run φ u,f L-z⟫_ℂ (⟪run φ u,f L⟫_ℂ-⟪run φ u,z⟫_ℂ)).trans_lt
    ((add_lt_add (r.trans_lt ((lt_div_iff₀ o).mp v)) d).trans_eq (add_halves _))
  rw [_root_.inner_sub_left,_root_.inner_sub_right,_root_.inner_sub_right,
    sub_add_cancel] at t
  exact t

lemma weak (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (u v : Packet) (x : E) :
    Tendsto (fun L => ⟪x,run φ (far L u v)⟫_ℂ) atTop
      (𝓝 ⟪x,R₀ (vacuumPart A (run φ u)) (run φ v)⟫_ℂ) := by
  have j := (norm_limit p g u v).sqrt
  simp only [sqrt_sq (norm_nonneg _)] at j
  refine dense_test g j (fun w => ?_) x
  have h := distant p g u v rightUnit w
  rw [at_unit g,← e] at h
  exact h.congr' ((empty_far g w).mono fun L t => by rw [t])

#print axioms empty_far
#print axioms dense_test
#print axioms weak

end YMCS.Marked.InfiniteBox.Multiples
