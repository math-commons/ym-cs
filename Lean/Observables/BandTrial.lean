import BandPhysical

/-!
# Rayleigh readings on an arbitrary orthonormal family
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

def overlap (H : Strip.Cutoff.Panel) (v : Fin d → V H) (i : H.J) :=
  ∑ k, ‖⟪v k,frame H i⟫_ℂ‖^2

lemma overlap_nn (v : Fin d → V H) (i : H.J) : 0 ≤ overlap H v i :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma overlap_le (o : Orthonormal ℂ v) (i : H.J) : overlap H v i ≤ 1 :=
  (Orthonormal.sum_inner_products_le (frame H i) (s:=univ) o).trans_eq
    (by rw [(frame H).orthonormal.norm_eq_one,one_pow])

lemma entry_norm (x y : V H) :
    (⟪x,y⟫_ℂ * ⟪y,x⟫_ℂ).re = ‖⟪x,y⟫_ℂ‖^2 := by
  rw [← inner_conj_symm y x,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

lemma overlap_sum (o : Orthonormal ℂ v) : ∑ i, overlap H v i = d := by
  unfold overlap
  rw [sum_comm]
  have w (k : Fin d) : ∑ i, ‖⟪v k,frame H i⟫_ℂ‖^2 = 1 := by
    simp_rw [← entry_norm]
    rw [← Complex.re_sum,(frame H).sum_inner_mul_inner,inner_self_eq_norm_sq_to_K,
      o.norm_eq_one]
    simp
  simp [w]

def ray (H : Strip.Cutoff.Panel) (m : ℕ) (x : V H) := Complex.re ⟪x,tick H m x⟫_ℂ

lemma total_ray (v : Fin d → V H) (m : ℕ) :
    ∑ k, ray H m (v k) = ∑ i, (basis H).e i ^ m * overlap H v i := by
  have w (k : Fin d) : ray H m (v k) = ∑ i,
      (basis H).e i ^ m * ‖⟪v k,frame H i⟫_ℂ‖^2 := by
    rw [ray,← (frame H).sum_inner_mul_inner,Complex.re_sum]
    exact sum_congr rfl fun i _ => by rw [tick_coeff,entry_norm]
  simp_rw [w,overlap,mul_sum]
  rw [sum_comm]

def first (H : Strip.Cutoff.Panel) (r : ℕ) :=
  univ.filter (fun i => ((listing H).symm i).val < r)

lemma first_overlap (o : Orthonormal ℂ v) (r : ℕ) :
    ∑ i ∈ first H r, overlap H v i ≤ r := by
  have a : (first H r).card ≤ (range r).card :=
    card_le_card_of_injOn (fun i => ((listing H).symm i).val)
      (fun _ h => mem_range.mpr (mem_filter.mp h).2)
      (fun _ _ _ _ e => (listing H).symm.injective (Fin.ext e))
  rw [card_range] at a
  refine le_trans (sum_le_sum (s:=first H r) (fun i _ => overlap_le o i)) ?_
  simpa using (show ((first H r).card:ℝ) ≤ r by exact_mod_cast a)

#print axioms overlap_nn
#print axioms overlap_le
#print axioms entry_norm
#print axioms overlap_sum
#print axioms total_ray
#print axioms first_overlap

end YMCS.Five.Exterior.Slab.Band
