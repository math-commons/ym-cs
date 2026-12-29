import WilsonNoise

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

variable (p : J → Point N 1) (hr : 0 ≤ r)

def chart (ρ : ℝ) (u : Vacuum.Space N) : Field N := fun e => edge ρ (u e)
def Reads (T : Input N J) (v : Value (J →₀ ℕ)) (u : Vacuum.Space N) :=
  (∀ e i, |u e i| ≤ 1) ∧ ∀ e i, evaluate v (T e i) = ((u e i):ℂ)

lemma eval_atom (v : Value (J →₀ ℕ)) (z : ℂ) : evaluate v (atom 0 z) = z := by
  change test _ _ = _
  rw [basis_eval,v.zero,one_mul]

abbrev ev (v : Value (J →₀ ℕ)) (M : Coeff N J) : Kernel N := M.map (evaluate v)

lemma ev_embed (v : Value (J →₀ ℕ)) (D : Kernel N) : ev v (embed _ D) = D := by
  ext a b
  simp only [ev,Matrix.map_apply,embed,constEntry,eval_atom]

lemma read_hop (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4) {T : Input N J} (ht : Fits p hr T 1)
    {v : Value (J →₀ ℕ)} {u : Vacuum.Space N} (hu : Reads T v u) (i : Axis) (b : Bool) (a c : State N) :
    evaluate v (hopShift (part T ρ) i b a c) = if step (source b a c) i = target b a c then
      factor i b a c * ((aim b (chart ρ u (source b a c,i))).val a.2.1 c.2.1 -
        (1:Block) a.2.1 c.2.1) else 0 := by
  rw [hopShift,of_apply]
  split
  · rw [map_mul,eval_atom,(part_bounds p hr hp hs T ht _ _ _ _).2.1 v
      (u (source b a c,i)) (hu.1 _) (hu.2 _)]
    rfl
  · exact map_zero _

lemma eval_pair (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4) {T : Input N J} (ht : Fits p hr T 1)
    {v : Value (J →₀ ℕ)} {u : Vacuum.Space N} (hu : Reads T v u) (i : Axis) :
    ev v (hopShift (part T ρ) i false + hopShift (part T ρ) i true) =
      kernel (chart ρ u) i - kernel 1 i := by
  ext a c
  simp only [ev,Matrix.map_apply,Matrix.add_apply,map_add,read_hop p hr hp hs ht hu,
    Matrix.sub_apply,kernel,of_apply,hop,shift,Pi.one_apply,factor,spinWeight,source,target,
    aim,Bool.false_eq_true,if_false,if_true,apply_ite star,star_zero,star_mul,sign_star]
  have h (U : SU) : star (U.val c.2.1 a.2.1) = (U⁻¹).val a.2.1 c.2.1 := rfl
  simp only [h,inv_one]
  simp only [show (1:SU).val = 1 from rfl]
  split_ifs <;> ring

theorem perturb_read (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4) {T : Input N J} (ht : Fits p hr T 1)
    {v : Value (J →₀ ℕ)} {u : Vacuum.Space N} (hu : Reads T v u) :
    ev v (perturb ρ T) = dirac (chart ρ u) - dirac 1 := by
  change (evaluate v).mapMatrix (perturb ρ T) = _
  rw [perturb,assemble,map_neg,map_sum]
  have e (i : Axis) :
      (evaluate v).mapMatrix (hopShift (part T ρ) i false + hopShift (part T ρ) i true) =
      kernel (chart ρ u) i - kernel 1 i := eval_pair p hr hp hs ht hu i
  simp only [e,twice,sum_sub_distrib]
  abel


end
end YMCS.Torus.WilsonFree
