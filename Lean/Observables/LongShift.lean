import LongEnvelope

/-!
# Uniform comparison to the short box within the energy resolution window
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

def Admissible (sp : Spectrum (Stress.rect Z₀)) (d : ℕ) (γ : ℝ) (n : ℕ) (X Y T : ℝ) :=
  Flat (sp.L X Y) d ∨ T ≤ 2*n * exp (γ*(2*n))

theorem compare_time (sp : Spectrum (Stress.rect Z₀))
    (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d C μ)
    (p : 0 < d) (b : 0 < C) (v : 0 < μ) (q : 0 ≤ γ) (j : γ < μ/2)
    (h : AllBoxes l ρ) (s : 0 < ρ) (w : Upper P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ∀ᶠ n in atTop, ∀ X Y, crossSection n M X Y →
      ∀ T, 2*(n:ℝ) ≤ T → Admissible sp d γ n X Y T →
      dist (torus l X Y P T) (torus l X Y P (2*n)) ≤ K*exp (-(μ/2-γ))^n := by
  obtain ⟨H,e,m⟩ := bounded_norm h s w
  have c : 0 < allowance C := by unfold allowance; positivity
  refine ⟨√(16*H*allowance C),sqrt_nonneg _,fun M => ?_⟩
  have y := grow_two.eventually ((exp_fades (sub_pos.mpr j) (allowance C)).eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))
  filter_upwards [m M,upper_fits w,clear_late w.1 M,eventually_gt_atTop 0,y,
      grow_two.eventually (bands a p v b sp M)] with n m₁ g k i o u
  intro X Y r t l₁ t₁
  obtain ⟨x,y⟩ := r.pos i
  obtain ⟨d₀,h₀⟩ := m₁ _ _ r
  have r₀ := short_error f g i x y l₁ d₀ (k _ _ r _ le_rfl) (k _ _ r t l₁)
  have p₀ : 0 ≤ rp l X Y P (2*n) := by
    rw [← anchor] at d₀ ⊢
    exact positive_rp (spatial x) (spatial y) l g (by omega) d₀
  have p₁ := (u X r.1 Y r.2).price x y q o.le (sub_nonneg.mpr l₁) (by
    rw [add_sub_cancel];exact t₁)
  rw [add_sub_cancel] at p₁
  apply le_of_sq_le_sq _ (by positivity)
  refine r₀.trans ((mul_le_mul_of_nonneg_left p₁ p₀).trans
    ((mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_eq ?_))
  rw [mul_pow,Real.sq_sqrt (by positivity),← exp_nat_mul,← exp_nat_mul]
  push_cast
  ring_nf

#print axioms compare_time

end YMCS.Marked.InfiniteBox.Cylinder
