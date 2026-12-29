import TimeCloverLimit

/-!
# Every separated clover product at sufficiently long time periods
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Response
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

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}

def curve (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (X Y : ℝ) (P : Plan m) (T : ℝ) :=
  π₀ (torus l X Y P T)

def sample (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (P : Plan m) (n : ℕ) :=
  part π₀ l A B (shift P (offset P)) n

theorem late (l : ℕ) (r : Separated A.size B.size P) :
    ∀ᶠ n in atTop, ∀ π₀ : ℂ →L[ℝ] ℝ, (∀ z, |π₀ z| ≤ ‖z‖) →
      Stress.Time.All Mesh.a BoxControl.fine (sample π₀ l A B P n)
        (fun u => curve π₀ l A.size B.size P (length n+u)) := by
  obtain ⟨Z,v,f⟩ := Stress.actual l
  obtain ⟨L,k⟩ := eventually_atTop.mp
    ((r.clear A.pos B.pos).and (r.moved.1.clear A.pos B.pos))
  filter_upwards [eventually_gt_atTop 0,r.moved.fits,
    length_top.eventually ((r.moved.pair r.moved).clear A.pos B.pos),
    length_top.eventually (eventually_ge_atTop L)] with n a b c d π₀ p j
  apply (responses (A:=A) (B:=B) f v b a c
    (fun t u => (k t (d.trans u.le)).2) p j).replace (fun _ _ => rfl)
  intro u y
  have h := (k _ (d.trans (le_add_of_nonneg_right y.le))).1
  exact congrArg π₀ (translation l h (offset P)).symm

lemma remove_shift (f : ℝ → ℝ) (r : ℕ) (T R : ℝ)
    (y : HasDerivAt (iteratedDeriv r (fun t => f (R+t)))
      (iteratedDeriv (r+1) (fun t => f (R+t)) (T-R)) (T-R)) :
    HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r+1) f T) T := by
  rw [iteratedDeriv_comp_const_add,iteratedDeriv_comp_const_add] at y
  simp only [add_sub_cancel] at y
  have h := (hasDerivAt_id' T).sub_const R
  have k := y.comp T h
  simpa only [Function.comp_def,add_sub_cancel,mul_one] using k

def Reads (l : ℕ) (A B : Beam) (P : Plan m) (n : ℕ) (π₀ : ℂ →L[ℝ] ℝ) :=
  ∀ (j : ℕ) (T : ℝ), length n < T →
    HasDerivAt (iteratedDeriv j (curve π₀ l A.size B.size P))
      (iteratedDeriv (j+1) (curve π₀ l A.size B.size P) T) T ∧
    ∀ M, Stress.tracks Mesh.a BoxControl.fine M (T-length n) →
      Tendsto (fun w => Stress.Time.step w.a (sample π₀ l A B P n w) j (M w))
        BoxControl.fine (𝓝 ((-1:ℝ)^j * iteratedDeriv j (curve π₀ l A.size B.size P) T))

theorem actual (l : ℕ) (r : Separated A.size B.size P) :
    ∀ᶠ n in atTop, Reads l A B P n Complex.reCLM ∧ Reads l A B P n Complex.imCLM := by
  filter_upwards [late l r] with n h
  have y (π₀ : ℂ →L[ℝ] ℝ) (p : ∀ z, |π₀ z| ≤ ‖z‖) : Reads l A B P n π₀ := by
    intro j T a
    have d := h π₀ p
    refine ⟨remove_shift _ j T (length n) (d.has j (sub_pos.mpr a)),?_⟩
    intro M m
    have v := d.read j _ (sub_pos.mpr a) M m
    simp only [iteratedDeriv_comp_const_add,add_sub_cancel] at v
    exact v
  exact ⟨y _ Complex.abs_re_le_norm,y _ Complex.abs_im_le_norm⟩

#print axioms late
#print axioms remove_shift
#print axioms actual

end YMCS.Marked.InfiniteBox.Cylinder.Response
