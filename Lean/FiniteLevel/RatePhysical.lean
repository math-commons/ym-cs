import RateLaw
/-!
# The rate transfers to the continuum clover reconstruction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
open Strip.Cutoff Integrated
theorem Gives.certify (w : Gives x A) (a : Candidate 1 l P) (c : 0 < R)
    (d : 1/(1+x) ≤ purity (box P R) 2 2) : Certified l (A/R) := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  obtain ⟨_,j⟩ := w b.trace c (by rw [price_defect];linarith only [d])
  exact j.certify b f

theorem Gives.copies (w : Gives x A) (a : Candidate 1 l P) (p : 0 < d)
    (h : Copies (Stress.rect (relative P 1)) d) (c : 0 < R)
    (j : 1/(1+x) ≤ (d:ℝ) * purity (box P R) 2 2) : Ranked l d (A/R) := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  have q := h.trace p b.trace
  obtain ⟨_,e⟩ := w q c (by rw [reduced_defect _ p,price_defect,sub_sub_cancel];linarith only [j])
  exact certify_rank f p e.rate (fun _ v t => restore_full p (e.fast q v t))

theorem Gives.apply (w : Gives x A) (j : 0 < S) (c : 0 < R)
    (p : 1/(1+x) ≤ r) (b : Input l S R r) : Certified l (A/R) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  apply w.certify a c
  refine p.trans ?_
  rcases b with b|b|b
  · exact ge_of_tendsto_of_frequently (square_limit one_pos a c j) b
  · have f := ge_of_tendsto_of_frequently (raw_double_limit one_pos a c j) b
    have v : (2:ℝ) ∈ Set.Icc 1 2 := by norm_num
    exact f.trans (exp_le_exp.mpr (double_density (unpriced one_pos a c) v v))
  simpa only [sub_sub_cancel] using b.lower a j c (by norm_num) (by norm_num)

theorem small_physical (p : 0 < δ) (u : δ < 1) (a : SmallOdds δ x) (j : 0 < S) (c : 0 < R)
    (g : Input l S R (1/(1+x))) : Certified l ((log (2/x)-1-8*δ)/R) :=
  Gives.apply (SmallOdds.bound p u a) j c le_rfl g

#print axioms Gives.certify
#print axioms Gives.copies
#print axioms Gives.apply
#print axioms small_physical
end YMCS.Marked.FiniteLevel.Rectangle.Quant
