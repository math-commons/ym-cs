import CylinderPoints

/-!
# The cylinder test is precisely eventual separation on long tori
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

lemma late_ne {x y : ℝ} (u : x ≠ y) :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℤ, x/T-y/T ≠ (a:ℝ) := by
  filter_upwards [eventually_gt_atTop |x-y|] with t z
  have b := (abs_nonneg _).trans_lt z
  intro a e
  rw [← sub_div,div_eq_iff b.ne'] at e
  rw [e,abs_mul,abs_of_pos b] at z
  have v : |a| < 1 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (z.trans_le (one_mul t).symm.le) b.le)
  have j := abs_lt.mp v
  exact u (sub_eq_zero.mp (by simpa [show a=0 by omega] using e))

lemma Separated.clear (h : Separated X Y P) (x : 0 < X) (y : 0 < Y) :
    ∀ᶠ T : ℝ in atTop, Clear P (cell T X Y) := by
  have w : ∀ᶠ T : ℝ in atTop, ∀ i j, P.pos i 2 ≠ P.pos j 2 →
      ∀ a : ℤ, P.pos i 2 / T - P.pos j 2 / T ≠ (a:ℝ) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun e => late_ne e
  filter_upwards [w,eventually_gt_atTop 0] with t b p
  refine ⟨fun i => ?_,fun i j u => ?_⟩
  · fin_cases i
    · exact x
    · exact y
    · exact p
  rcases h i j u with q|⟨k,r,q⟩
  · exact ⟨2,b i j q⟩
  refine ⟨k,?_⟩
  change ∀ a : ℤ, P.pos i k / cell t X Y k - P.pos j k / cell t X Y k ≠ (a:ℝ)
  rwa [show cell t X Y k = cell 1 X Y k by fin_cases k <;> first | rfl | exact (r rfl).elim]

theorem separated_iff (x : 0 < X) (y : 0 < Y) :
    Separated X Y P ↔ ∀ᶠ T : ℝ in atTop, Clear P (cell T X Y) := by
  refine ⟨fun h => h.clear x y,?_⟩
  intro h i j r
  obtain ⟨t,_,v⟩ := h.exists
  obtain ⟨k,b⟩ := v i j r
  change ∀ a : ℤ, P.pos i k / cell t X Y k - P.pos j k / cell t X Y k ≠ (a:ℝ) at b
  by_cases q : k=2
  · exact Or.inl (fun u => b 0 (by simp [q,u]))
  rw [show cell t X Y k = cell 1 X Y k by fin_cases k <;> first | rfl | exact (q rfl).elim] at b
  exact Or.inr ⟨k,q,b⟩

#print axioms late_ne
#print axioms Separated.clear
#print axioms separated_iff

end YMCS.Marked.InfiniteBox.Cylinder
