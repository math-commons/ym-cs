import BoxRealSide

/-!
# Uniform bounds for all attached slabs in a fixed range of aspect ratios
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)

def between (n : ℕ) (M x : ℝ) := length n ≤ x ∧ x ≤ M*n

def Charges (l n : ℕ) (M K E : ℝ) :=
  ∀ (A B : Beam) (u : ℝ), between n M A.size → between n M B.size →
    length n ≤ u → length n + u ≤ M*n →
    ∀ᶠ w in BoxControl.fine, tollAt l A B n u w ≤ K ∧ |price l A B n u w| ≤ E

theorem charges (f : Replicas.Profile l Z₀) (g : Fast (Stress.rect Z₀) z d (pref d) μ)
    (v : 0 < μ) (p : 0 < d) (M : ℝ) :
    ∀ᶠ n in atTop, Charges l n M ((3*(d:ℝ))^2) (32*small d μ n) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  have y := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -(μ/2) < 0))).const_mul (pref d))
  rw [mul_zero] at y
  have t : Tendsto (small d μ) atTop (𝓝 0) := y.congr fun n => by
    rw [BoxControl.small,← exp_nat_mul];congr 2;ring
  have k : (1:ℝ) ≤ d := by exact_mod_cast p
  filter_upwards [h.eventually (g (4*M)),t.eventually (gt_mem_nhds
    (by linarith : 0 < (d:ℝ)/2)),eventually_gt_atTop 0] with n x e q
  intro A B u a b j m
  have i := BoxControl.positive q
  have l₀ : (n:ℝ)/2 ≤ length n := by unfold BoxControl.length; linarith
  have l₁ : 4*M*((n:ℝ)/2) = 2*(M*n) := by ring
  have u₀ := i.trans_le j
  have c := x
  have ax : A.size ∈ Set.Icc ((n:ℝ)/2) (4*M*((n:ℝ)/2)) :=
    ⟨l₀.trans a.1,by linarith [a.2]⟩
  have bx : B.size ∈ Set.Icc ((n:ℝ)/2) (4*M*((n:ℝ)/2)) :=
    ⟨l₀.trans b.1,by linarith [b.2]⟩
  have base := c (length n) ⟨l₀,by linarith⟩ _ ax _ bx
  have mid := c (length n+u) ⟨by linarith,by linarith⟩ _ ax _ bx
  have add := c u ⟨by linarith,by linarith⟩ _ ax _ bx
  have top := c (length n+u+u) ⟨by linarith,by linarith⟩ _ ax _ bx
  have s₁ : weight Z₀ A B n u < (3*(d:ℝ))^2 := by
    rw [weight_eq _ _ _ _ _ z]
    exact ratio_bound k e.le base add mid
  have s₂ : |LengthChange.factor Z₀ A.size B.size (length n) (length n+u+u)| <
      32*small d μ n := by
    have r : 0 < small d μ n := mul_pos (LimitRank.pref_pos _) (exp_pos _)
    rw [BoxControl.ratio_identity _ _ _ _ _ z,show
      (length n+(length n+u+u))/2=length n+u by ring]
    exact (BoxControl.ratio k e.le base top mid).trans_lt (by linarith)
  exact ((limit_toll f A B q u₀).eventually (gt_mem_nhds s₁) |>.mono fun _ r => le_of_lt r).and
    ((limit_price f A B q u₀).abs.eventually (gt_mem_nhds s₂) |>.mono fun _ r => le_of_lt r)

#print axioms charges

end YMCS.Marked.InfiniteBox
