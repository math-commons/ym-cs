import VolumeGrid
/-!
# A common geometric sequence of Wilson meshes at fixed physical radius
Triples are time-first. Spatial entries occupy axes 0 and 1 in the regulator.
The value 0 in a shape is padded to 1 just to make the log function total.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

structure Schedule where
  R : ℝ
  H : ℕ
  ell : ℕ
  pos : 0 < R
  many : 2 ≤ H
  grows : 1 < ell

namespace Schedule

variable (B : Schedule)

def count (j : ℕ) := B.H * B.ell^j
lemma count_two (j : ℕ) : 2 ≤ B.count j :=
  B.many.trans (Nat.le_mul_of_pos_right _ (pow_pos (lt_trans Nat.zero_lt_one B.grows) _))

lemma count_pos (j : ℕ) : 0 < B.count j := two_pos.trans_le (B.count_two _)

def spacing (j : ℕ) := B.R / (B.count j:ℝ)
lemma spacing_pos (j : ℕ) : 0 < B.spacing j :=
  div_pos B.pos (Nat.cast_pos.mpr (B.count_pos _))

lemma spacing_exact (j : ℕ) : B.spacing j * B.count j = B.R :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (B.count_pos j).ne')

lemma spacing_zero : Tendsto B.spacing atTop (𝓝 0) := by
  have a : Tendsto B.count atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (two_pos.trans_le B.many))
      (tendsto_pow_atTop_atTop_of_one_lt B.grows)
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp a)

def side (j n : ℕ) : ℕ+ :=
  ⟨max 1 n * B.count j,Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (B.count_pos j)⟩

lemma side_two (j n : ℕ) : 2 ≤ (B.side j n).val :=
  (B.count_two j).trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))

lemma side_exact (j : ℕ) {n : ℕ} (p : 0 < n) : (B.side j n).val = n * B.count j := by
  change max 1 n * B.count j = _
  rw [max_eq_right (show 1 ≤ n from p)]

def mesh (j : ℕ) (s : Shape3) : Mesh B.R where
  a := B.spacing j
  pos := B.spacing_pos j
  sides := ![B.side j s.2.1,B.side j s.2.2,B.side j s.1]
  counts i := by fin_cases i <;> exact B.side_two j _
  ref := ⟨B.count j,B.count_pos j⟩
  ref_count := B.count_two j
  nearest := by
    change |B.spacing j * (B.count j:ℝ) - B.R| ≤ B.spacing j / 2
    rw [spacing_exact,sub_self,abs_zero]
    exact (half_pos (B.spacing_pos j)).le

def logs (l j : ℕ) : Logs := fun s => physicalLog 1 l (B.mesh j s)

lemma side_length (j : ℕ) {n : ℕ} (p : 0 < n) :
    B.spacing j * ↑(B.side j n).val = (n:ℝ)*B.R := by
  rw [B.side_exact j p,Nat.cast_mul,← B.spacing_exact j]
  ring

def square (j t : ℕ) := B.mesh j (t,2*t,2*t)

lemma exact_periods (j : ℕ) {t : ℕ} (p : 0 < t) :
    lengths (B.square j t) =
      ObservationGrid.cell (t*B.R) (2*(t*B.R)) (2*(t*B.R)) := by
  have h := B.side_length j (Nat.mul_pos (by decide : 0 < 2) p)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at h
  funext i
  fin_cases i
  · exact h
  · exact h
  · exact B.side_length j p

lemma approaches {t : ℕ} (p : 0 < t) :
    Tendsto (fun j => B.square j t) atTop (shapeFilter B.R (t*B.R) (2,2)) := by
  apply tendsto_comap_iff.mpr
  have v : Tendsto (fun j => lengths (B.square j t)) atTop
      (𝓝 (ObservationGrid.cell (t*B.R) (2*(t*B.R)) (2*(t*B.R)))) := by
    simp_rw [B.exact_periods _ p]
    exact tendsto_const_nhds
  exact B.spacing_zero.prodMk_nhds v

theorem copy_eq (j : ℕ) {t m : ℕ} (p : 0 < t) (q : 0 < m) :
    replicateSides (timeCopies ⟨m,q⟩) (B.square j t) = B.mesh j (m*t,2*t,2*t) := by
  have a : (replicateSides (timeCopies ⟨m,q⟩) (B.square j t)).sides =
      (B.mesh j (m*t,2*t,2*t)).sides := by
    funext i
    apply Subtype.ext
    fin_cases i
    · change (1:ℕ) * (B.side j (2*t)).val = (B.side j (2*t)).val
      rw [one_mul]
    · change (1:ℕ) * (B.side j (2*t)).val = (B.side j (2*t)).val
      rw [one_mul]
    · change m * (B.side j t).val = (B.side j (m*t)).val
      rw [side_exact _ _ p,side_exact _ _ (Nat.mul_pos q p),Nat.mul_assoc]
  exact Mesh.mk.injEq .. |>.mpr ⟨rfl,a,rfl⟩

theorem copied_log (l j : ℕ) {t m : ℕ} (p : 0 < t) (q : 0 < m) :
    Slab.rawMoment 1 l (B.square j t) m =
      exp (B.logs l j (m*t,2*t,2*t) - m * B.logs l j (t,2*t,2*t)) := by
  rw [Slab.rawMoment,dif_pos q,B.copy_eq j p q]
  rfl

end Schedule

#print axioms Schedule.spacing_zero
#print axioms Schedule.exact_periods
#print axioms Schedule.approaches
#print axioms Schedule.copy_eq
#print axioms Schedule.copied_log

end FiveBox
end YMCS.Marked.FiniteLevel
