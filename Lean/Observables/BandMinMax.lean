import BandTrial

/-!
# Bounding the d-th heat weight by a sum of Rayleigh deficits
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
open scoped InnerProductSpace ComplexConjugate
variable {H : Strip.Cutoff.Panel} {m r : ℕ} {c : ℝ}
  {v : Fin d → V H}

lemma beyond {i : H.J} (h : i ∉ first H r) :
    (basis H).e i ≤ Strip.Cutoff.raw H r := by
  obtain ⟨j,rfl⟩ := (listing H).surjective i
  have s : r ≤ j.val := le_of_not_gt fun v => h (by simp [first,v])
  have l : r < Fintype.card H.J := s.trans_lt j.isLt
  simp only [Strip.Cutoff.raw,pad,dif_pos l]
  exact sorted H (show (⟨r,l⟩:Fin (Fintype.card H.J)) ≤ j from s)

lemma ray_major (o : Orthonormal ℂ v) (m r : ℕ) :
    ∑ k, ray H m (v k) ≤ Strip.Cutoff.raw H r ^ m * d +
      (Strip.Cutoff.raw H 0 ^ m - Strip.Cutoff.raw H r ^ m) * r := by
  let q := Strip.Cutoff.raw H r ^ m
  let u := Strip.Cutoff.raw H 0 ^ m
  have h : Antitone (Strip.Cutoff.raw H) := pad_down (fun _ => (basis H).nn _) (sorted H)
  have a : q ≤ u := pow_le_pow_left₀ (raw_nn H r) (h (Nat.zero_le r)) m
  rw [total_ray]
  calc
    _ ≤ ∑ i, (q*overlap H v i + if i ∈ first H r then (u-q)*overlap H v i else 0) := by
      apply sum_le_sum
      intro i _
      split
      · rw [← add_mul,add_sub_cancel]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ((basis H).nn i) (tick_top H i) m) (overlap_nn v i)
      · next h =>
          rw [add_zero]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ ((basis H).nn i) (beyond h) m) (overlap_nn v i)
    _ = q*d + (u-q) * ∑ i ∈ first H r, overlap H v i := by
      rw [sum_add_distrib,← mul_sum,overlap_sum o,← sum_filter,filter_mem_eq_inter,
        univ_inter,← mul_sum]
    _ ≤ _ := by gcongr; exact first_overlap o r

theorem ray_lower (o : Orthonormal ℂ v) (p : 0 < d) (m : ℕ)
    (h : Strip.Cutoff.raw H 0 ^ m ≤ K) :
    K - ∑ k, (K - ray H m (v k)) ≤ Strip.Cutoff.raw H (d-1) ^ m := by
  have b := ray_major o m (d-1)
  have t := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (d-1))
  rw [Nat.cast_sub p, Nat.cast_one] at b t
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

#print axioms beyond
#print axioms ray_major
#print axioms ray_lower

end YMCS.Five.Exterior.Slab.Band
