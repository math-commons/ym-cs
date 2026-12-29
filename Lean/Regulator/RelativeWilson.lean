import WilsonResolvent

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ}
variable {K : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}

def relative (ρ : ℝ) (T : Input N J) (V : Coeff N J) (S : Input N J) :=
  -(V * (perturb ρ S - perturb ρ T))

def size (r K ρ : ℝ) := 4*K*initial r ρ

variable {T S U : Input N J} {V : Coeff N J} (b : Base p r K ρ T V)

lemma Fits.expand {x y : ℝ} (h : Fits p hr S x) (e : x ≤ y) : Fits p hr S y :=
  fun a i => (h a i).trans e

lemma size_nn (d : Disk r K ρ) : 0 ≤ size r K ρ :=
  mul_nonneg (mul_nonneg (by norm_num) d.data.bound.le) (initial_pos d.hp _)

lemma small (d : Disk r K ρ) : size r K ρ ≤ 1/4 := by
  unfold size
  linarith only [d.tiny]

include b

lemma comparison : lattice ρ T * (1 - relative ρ T V S) = lattice ρ S := by
  rw [relative,sub_neg_eq_add,mul_add,mul_one,← mul_assoc,b.right,one_mul,lattice,lattice]
  abel

lemma rel_rows (h : Fits p b.disk.data.pos.le S 1) :
    Rows (actual site p b.disk.data.pos.le) (relative ρ T V S) (size r K ρ) := by
  have s := perturb_row p _ b.disk.hp b.disk.hs h
  have t := perturb_row p _ b.disk.hp b.disk.hs b.fits
  rw [relative,sub_eq_add_neg]
  refine KernelInverse.negate (mono (product b.rows (pair s (KernelInverse.negate t))
    (add_nonneg (initial_pos b.disk.hp r) (initial_pos b.disk.hp r))) ?_)
  unfold size initial
  exact le_of_eq (by ring)

lemma rel_change {ε : ℝ} (h : Fits p b.disk.data.pos.le S (1/2))
    (u : Fits p b.disk.data.pos.le U 1) (e : 0 ≤ ε)
    (diff : Fits p b.disk.data.pos.le (S-U) ε) :
    Rows (actual site p b.disk.data.pos.le) (relative ρ T V S - relative ρ T V U) (size r K ρ * ε) := by
  have z := perturb_lip p _ b.disk.hp b.disk.hs u h e diff
  rw [relative,relative,← neg_sub',← mul_sub,sub_sub_sub_cancel_right]
  refine KernelInverse.negate (mono (product b.rows z
    (mul_nonneg (initial_pos b.disk.hp _) (by positivity))) ?_)
  unfold size initial
  exact le_of_eq (by ring)

lemma at_read {v : Value (J →₀ ℕ)} {t : Vacuum.Space N} (ht : Reads T v t) :
    ev v V * dirac (chart ρ t) = 1 ∧ dirac (chart ρ t) * ev v V = 1 := by
  rw [← lattice_read b.disk b.fits ht]
  exact ⟨(map_mul (evaluate v).mapMatrix V (lattice ρ T)).symm.trans
    (by rw [b.left,map_one]),(map_mul (evaluate v).mapMatrix (lattice ρ T) V).symm.trans
    (by rw [b.right,map_one])⟩

lemma dirac_unit {v : Value (J →₀ ℕ)} {t : Vacuum.Space N} (ht : Reads T v t) :
    (dirac (chart ρ t)).det ≠ 0 := by
  have h := congrArg Matrix.det (at_read b ht).1
  rw [det_mul,det_one] at h
  exact right_ne_zero_of_mul_eq_one h

lemma at_pair (h : Fits p b.disk.data.pos.le S 1)
    {v : Value (J →₀ ℕ)} {t s : Vacuum.Space N} (ht : Reads T v t) (hs : Reads S v s) :
    dirac (chart ρ t) * (1 - ev v (relative ρ T V S)) = dirac (chart ρ s) := by
  rw [← lattice_read b.disk b.fits ht,← lattice_read b.disk h hs]
  have a := congrArg (evaluate v).mapMatrix (comparison b (S := S))
  rw [map_mul,map_sub,map_one] at a
  exact a


end
end YMCS.Torus.WilsonFree
