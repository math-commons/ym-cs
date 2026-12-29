import WilsonSpacePlaceTranslate
/-!
# An if and only if test for sharp spatial displacement regularity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {v w : ∀ i, Plane.Base (N i)} {Y : ∀ i, Spatial (N i)}
    (d : OpenData N b k (fun i => boxSquare (N i) (a i)) θ atTop)
    (y : OpenData N b k Y θ atTop)


lemma step_x (N : Shape) (m : ℤ) : m • ((1,0):Plane.Base N) = offset N m 0 := by
  rw [offset,zero_smul,add_zero]

lemma step_y (N : Shape) (m : ℤ) : m • ((0,1):Plane.Base N) = offset N 0 m := by
  rw [offset,zero_smul,zero_add]

include d

theorem antipodal_loss (h : regular N b k a θ)
    {f : ℕ → ℕ} (g : Tendsto f atTop atTop) {v : ∀ i, Plane.Base (N (f i))}
    (c : closeSpace (N ∘ f) v) :
    Tendsto (fun i => loss (antipodal N b k a (f i)) (v i)) atTop (𝓝 0) := by
  have u := d.pull g
  have m := h f g _ u (1/2) (by norm_num) (middle (N ∘ f)) (u.prices.samples _)
    v (fun _ => 0) (by simpa using c)
  have l := (Complex.continuous_re.continuousAt.tendsto.comp m).neg
  rw [Complex.zero_re,neg_zero] at l
  refine l.congr (fun i => ?_)
  change -(across (b (f i)) k (atPlace (v i) (a (f i))) (boxSquare _ _) (middle N (f i)) -
    across (b (f i)) k (atPlace 0 (a (f i))) (boxSquare _ _) (middle N (f i))).re = _
  simp only [loss,antipodal,planeKernel,spatial,Complex.sub_re]
  ring

theorem sharp_iff (lt : θ < 1) :
    regular N b k a θ ↔ spatialTight N (antipodal N b k a) := by
  refine ⟨?_,regular_of_tight d lt⟩
  intro h
  constructor
  · apply (invisible_iff (antipodal_bounded d)
      (fun i => Nat.cast_pos.mpr (N i 0).pos)).mp
    intro f g m r
    exact antipodal_loss d h g ⟨m,fun _ => 0,fun i => step_x (N (f i)) (m i),r,
      by simp only [Int.cast_zero,zero_div]; exact tendsto_const_nhds⟩
  apply (invisible_iff (antipodal_bounded d)
    (fun i => Nat.cast_pos.mpr (N i 1).pos)).mp
  intro f g m r
  exact antipodal_loss d h g ⟨fun _ => 0,m,fun i => step_y (N (f i)) (m i),
    by simp only [Int.cast_zero,zero_div]; exact tendsto_const_nhds,r⟩

#print axioms antipodal_loss
#print axioms sharp_iff
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
