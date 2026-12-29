import LongGeometry

/-!
# Bound the short reflected norm uniformly over growing bases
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

lemma bounded_norm (a : AllBoxes l ρ) (v : 0 < ρ) (p : Upper P) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ M, ∀ᶠ n in atTop, ∀ X Y, crossSection n M X Y →
      Clear (pair P P) (cell (2*n) X Y) ∧ rp l X Y P (2*n) ≤ H := by
  obtain ⟨C,b,g⟩ := a _ (pair_inj p p)
  refine ⟨‖sign P‖*(‖plane l (pair P P)‖+C),by positivity,fun M => ?_⟩
  filter_upwards [g (2*max M 1)] with n h
  intro X Y y
  obtain ⟨e,m⟩ := h _ y.range
  refine ⟨e,(Complex.re_le_norm _).trans ?_⟩
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have t : C*exp (-ρ)^n ≤ C :=
    mul_le_of_le_one_right b (pow_le_one₀ (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr v.le)))
  rw [dist_eq_norm] at m
  unfold torus
  linarith only [norm_sub_norm_le (physical l (pair P P) (cell (2*n) X Y))
    (plane l (pair P P)),m,t]

lemma upper_fits (p : Upper P) : ∀ᶠ n in atTop, Fits P (3*n) := by
  have v : ∀ᶠ n : ℕ in atTop, ∀ j, P.pos j 2 < n :=
    eventually_all.mpr fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [v] with n b
  intro j
  refine ⟨p.2 j,?_⟩
  push_cast
  linarith [b j]

theorem short_error (f : Replicas.Profile l Z₀) (g : Fits P (3*n)) (q : 0 < n)
    (x : 0 < X) (y : 0 < Y) (p : 2*(n:ℝ) ≤ T)
    (i : Clear (pair P P) (cell (2*n) X Y))
    (j : Clear P (cell (2*n) X Y)) (k : Clear P (cell T X Y)) :
    dist (torus l X Y P T) (torus l X Y P (2*n))^2 ≤
      rp l X Y P (2*n) * LengthChange.factor Z₀ X Y (2*n) (T+(T-2*n)) := by
  have h : 0 < 3*n := by omega
  have b := fun {u : ℝ} => time_error f (spatial x) (spatial y) g h (u:=u)
  rw [anchor] at b
  rcases p.eq_or_lt with e|e
  · subst T
    rw [dist_self,zero_pow (by decide),sub_self,add_zero,
      BoxControl.ratio_identity _ _ _ _ _ 0,add_self_div_two,← sq,
      div_self (by unfold LimitRank.Z;positivity),sub_self,mul_zero]
  have z := b (sub_pos.mpr e) i j
  rw [add_sub_cancel] at z
  exact z k

#print axioms bounded_norm
#print axioms upper_fits
#print axioms short_error

end YMCS.Marked.InfiniteBox.Cylinder
