import CrossSlabRefine

/-!
# A cutoff operator route to the conditional plane theorem

One ordered approximation can be chosen separately for each spatial
rectangle. All integer moments along that approximation must match one
and the same limiting heat trace. A common bulk subtraction cancels.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {f h b q x y D M t s L : ℝ} {r n : ℕ}
variable {X : ℕ → ℝ} {g : ℝ → ℝ} {F : Box} {τ : ℝ}

open LimitRank Torus.ObservationGrid

def Refinements (F : Box) (r : ℕ) (M : ℝ) :=
  ∀ x ∈ Set.Icc 1 (width r), ∀ y ∈ Set.Icc 1 (width r),
    ∃ Y : ℕ → ℕ → ℝ, Approx (fun t => F t x y) Y atTop ∧
      ∀ᶠ n in atTop, Witness (Y n) r M

theorem Refinements.window (a : Refinements F r M) : Window F r M := by
  intro x i y j X h
  obtain ⟨Y,e,v⟩ := a _ i _ j
  exact e.transfer h v

def shifted (F : Box) (z : ℝ) : Box := fun t x y => F t x y + t*x*y*z

lemma density_shifted (F : Box) (z : ℝ) (p : 0 < t) :
    dens (shifted F z) t t t = dens F t t t + z := by
  unfold LimitRank.dens shifted
  rw [add_div,mul_div_cancel_left₀ _ (by positivity : t*t*t ≠ 0)]

lemma drop_shift (F : Box) (z : ℝ) (r : ℕ) : cubeDrop (shifted F z) r = cubeDrop F r := by
  have p := one_pos.trans_le (width_ge r)
  simp only [cubeDrop,density_shifted _ _ p,density_shifted _ _ (by norm_num : (0:ℝ) < 1/2)]
  ring

theorem Window.shift (a : Window F r M) (z : ℝ) : Window (shifted F z) r M := by
  intro x i y j X h
  let b := -(x*y*z)
  have c : HeatList (fun t => F t x y - t*b) X := by
    rw [show (fun t => F t x y - t*b) = fun t => shifted F z t x y by
      funext t; unfold b shifted; ring]
    exact h
  have u : HeatList (fun t => F t x y) (fun i => exp b * X i) := c.restore
  have v := (above_iff u one_pos).mp (a x i y j _ u)
  rw [above_iff h one_pos]
  simpa only [thermal,rpow_one,mul_div_mul_left _ _ (exp_pos b).ne'] using v

lemma shift_box (P : Period → ℝ) (R z : ℝ) :
    box (slide P z) R = shifted (box P R) (R^3*z) := by
  funext t x y
  change P (ObservationGrid.cell (t*R) (x*R) (y*R)) + (t*R)*(x*R)*(y*R)*z =
    P (ObservationGrid.cell (t*R) (x*R) (y*R)) + t*x*y*(R^3*z)
  ring

theorem transfer_route {g R : ℝ} {k : ℤ} {P : Period → ℝ} (p : 0 < g)
    (u : Candidate g k P) (b : 0 < R) (j : 0 < r) (w : Window (box P R) r M)
    (d : cubeDrop (box P R) r + overhead r < M) (z : ℝ) :
    Result (box (slide P z) R) r ∧ ∃ μ, 0 < μ ∧ Strip.Reconstructs (box (slide P z) R) μ := by
  have h := actual_trace p u b z
  have e : Result (box (slide P z) R) r := by
    rw [shift_box] at h ⊢
    exact window_result h j (w.shift _) (by rw [drop_shift]; exact d)
  exact ⟨e,Strip.plane_gap e⟩

/-- The spectral and thermal estimates remain hypotheses, as does the
matching of physical words in the conditional reconstruction statement. -/
theorem physical_gap {g : ℝ} (k : ℤ) (p : 0 < g) :
    ∃ P, Candidate g k P ∧ TrueLimit g k P ∧
    ∀ {R : ℝ} {r : ℕ} {M : ℝ}, 0 < R → 0 < r → Refinements (box P R) r M →
      cubeDrop (box P R) r + overhead r < M →
      ∀ z : ℝ, Result (box (slide P z) R) r ∧
        ∃ μ, 0 < μ ∧ Strip.Reconstructs (box (slide P z) R) μ := by
  obtain ⟨P,a,v,_⟩ := Descent.common_profile k p
  exact ⟨P,a,v,fun b j c d => transfer_route p a b j c.window d⟩

end YMCS.Five.Exterior.Slab
