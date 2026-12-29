import SquareRate

/-!
# A common estimate on all rectangles in the dyadic window
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}

lemma density_drop (a : Trace F) (h : 0 < t) (i : x ∈ Set.Icc t (2*t))
    (j : y ∈ Set.Icc t (2*t)) :
    loss F t x y ≤ 8*F t t t - F (2*t) (2*t) (2*t) := by
  have u := h.trans_le i.1
  have v := h.trans_le j.1
  have w : t ≤ 2*t := by linarith
  have b := dens_anti a h h h le_rfl i.1 j.1
  have c := dens_anti a (h.trans_le w) u v le_rfl i.2 j.2
  have d := dens_anti a h u v w le_rfl le_rfl
  have p : 2*t*x*y ≤ 2*t*(2*t)*(2*t) :=
    mul_le_mul (mul_le_mul_of_nonneg_left i.2 (by positivity)) j.2 v.le (by positivity)
  have q := mul_le_mul p (sub_le_sub b c) (sub_nonneg.mpr d) (by positivity)
  have e : 2*t*x*y*(dens F t x y - dens F (2*t) x y) = 2*F t x y - F (2*t) x y := by
    unfold LimitRank.dens
    field_simp
  have l : 2*t*(2*t)*(2*t)*(dens F t t t - dens F (2*t) (2*t) (2*t)) =
      8*F t t t - F (2*t) (2*t) (2*t) := by
    unfold LimitRank.dens
    field_simp; ring
  rw [e,l] at q
  rw [loss,miss]
  linarith only [q,add_one_le_exp (F (2*t) x y - 2*F t x y)]

lemma SquareAt.cube (a : Trace F) (v : SquareAt F R α) :
    8*F (2*R) (2*R) (2*R) - F (2*(2*R)) (2*(2*R)) (2*(2*R)) ≤
      5 * exp (-α*(2*R)) := by
  have h := v.length
  have i : 0 < 2*R := by positivity
  have j : 0 < 2*(2*R) := by positivity
  have p : 0 ≤ defect F R := nonneg a h i i
  have b := corner_drop a v i i (show defect F R ≤ 4*defect F R by linarith only [p])
  have c := widen_once a h
  change loss F R (2*R) (2*(2*R)) ≤ stretch (defect F R) at c
  unfold stretch at c
  have e := corner_drop a v i j (by linarith only [c,p,sq_nonneg (defect F R)])
  have f := (widen_square a h (by linarith only [v.small])).trans (twice_linear v.small)
  have k := corner_drop a v j j (by linarith only [f,sq_nonneg (defect F R)])
  rw [a.turn i i j] at e
  rw [a.turn i j j] at k
  rw [show -α*(2*R) = -α*R + -α*R by ring,exp_add]
  linarith only [b,e,k,pow_le_pow_left₀ p v.start 2,sq_nonneg (exp (-α*R))]

theorem SquareAt.window (a : Trace F) (v : SquareAt F R α) :
    control F (2*R) (2*(2*R)) (5 * exp (-α*(2*R))) := by
  have h := v.length
  exact fun _ b _ c => (density_drop a (by positivity : 0 < 2*R) b c).trans (v.cube a)

#print axioms density_drop
#print axioms SquareAt.cube
#print axioms SquareAt.window

end YMCS.Five.Exterior.Slab
