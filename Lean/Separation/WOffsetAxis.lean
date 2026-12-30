import WOffsetScale
/-! Moving sharp values are stable along any separated projection. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ s t : ℝ}
    {X Y : ℕ → ℕ} {u d f : ℕ → ℤ} {v w : ∀ i, Plane.Base (M i)}

lemma small_step (l : Near (span M) atTop d s) (m : Near (span M) atTop f s)
    {c : ℝ} (p : 0 < c) (n : ℕ) :
    ∀ᶠ i in atTop, (n:ℝ)*|(f i:ℝ)-d i| < c * span M i := by
  unfold Near at l m
  have b := ((m.sub l).abs).const_mul (n:ℝ)
  rw [sub_self,abs_zero,mul_zero] at b
  filter_upwards [b.eventually (gt_mem_nhds p)] with i a
  have e : (0:ℝ) < span M i := by exact_mod_cast (M i 2).pos
  rw [← sub_div,abs_div,abs_of_pos e,← mul_div_assoc,div_lt_iff₀ e] at a
  exact a

def ratio (M : ℕ → Shape) (b₀ : ℕ → ℝ) (k : ℕ) (X Y : ℕ → ℕ)
    (u : ℕ → ℤ) (i : ℕ) (v : Plane.Base (M i)) :=
  StripFrame.read (b₀ i) k (X i) (Y i) v (u i)

theorem Setting.axis (D : Setting M b₀ k X Y θ α γ) (P : StripFrame)
    (x : s ∈ Set.Ioo γ (1-α)) (y : t ∈ Set.Ioo (0:ℝ) 1) (h : Near (span M) atTop u t)
    (l : Near (span M) atTop d s) (m : Near (span M) atTop f s)
    (v : ∀ i, Plane.Base (M i)) :
    Tendsto (fun i => ratio M b₀ k X Y u i (P.offset (v i) (f i)) -
      ratio M b₀ k X Y u i (P.offset (v i) (d i))) atTop (𝓝 0) := by
  obtain ⟨c,R,p,q⟩ := D.supports P x y l h
  apply sharp_motion (R:=R) (h:=fun i => f i-d i)
  · intro n
    filter_upwards [q,small_step l m p n] with i g e
    exact_mod_cast (e.trans_le g.1).le
  intro ε e
  have w : Tendsto (fun n : ℕ => 2 * modulus θ c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,g,n₀⟩ := ((w.eventually (gt_mem_nhds e)).and (eventually_ge_atTop 1)).exists
  refine ⟨charge θ (n/c),?_⟩
  filter_upwards [q,priced_later D.A,priced_later D.B] with i r A B
  have a := square_witness A B D.subcritical r.2.1 r.2.2 p r.1 n₀ (v i) (f i-d i) g.le
  rw [add_sub_cancel] at a
  exact a

#print axioms Setting.axis

end YMCS.Torus.WilsonLoop.Time.Separation
