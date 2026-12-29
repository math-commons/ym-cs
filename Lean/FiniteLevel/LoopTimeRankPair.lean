import LoopTimeRankProbe
/-!
# Dual evaluation separates all d squared stationary matrices
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Example
variable {d : ℕ}

def sample (v : Fin d × Fin d) : Mat d →ₗ[ℂ] ℂ where
  toFun B := B v.1.castSucc v.2.castSucc - B (Fin.last d) v.2.castSucc -
    (B v.1.castSucc (Fin.last d) - B (Fin.last d) (Fin.last d))
  map_add' _ _ := by simp only [Matrix.add_apply];ring
  map_smul' _ _ := by simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply];ring

lemma delta (i j : Fin d) :
    P d i.castSucc j.castSucc - P d (Fin.last d) j.castSucc = if i=j then 1 else 0 := by
  simp [P,mean,Matrix.one_apply,Ne.symm (Fin.castSucc_ne_last _)]

lemma deltaRight (i j : Fin d) :
    P d i.castSucc j.castSucc - P d i.castSucc (Fin.last d) = if i=j then 1 else 0 := by
  simp [P,mean,Matrix.one_apply,Fin.castSucc_ne_last]

lemma sample_history (v w : Fin d × Fin d) :
    sample v (history w) =
      if w=v then P d w.1.castSucc w.2.castSucc else 0 := by
  have b : sample v (history w) =
      (P d v.1.castSucc w.1.castSucc - P d (Fin.last d) w.1.castSucc) *
      P d w.1.castSucc w.2.castSucc *
      (P d w.2.castSucc v.2.castSucc - P d w.2.castSucc (Fin.last d)) := by
    simp only [sample,LinearMap.coe_mk,AddHom.coe_mk,entry]
    ring
  rw [b,delta,deltaRight]
  by_cases p : w.1=v.1
  · by_cases q : w.2=v.2
    · simp [Prod.ext p q]
    simp [p,q,show w ≠ v from fun h => q (congrArg Prod.snd h)]
  simp [Ne.symm p,show w ≠ v from fun h => p (congrArg Prod.fst h)]

lemma entry_ne (i j : Fin d) : P d i.castSucc j.castSucc ≠ 0 := by
  simp only [P,Matrix.sub_apply,Matrix.one_apply,mean,of_apply]
  split
  · have h : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 from (Nat.zero_lt_of_lt i.isLt).ne')
    field_simp [rate_ne]
    simp [h,rate_ne]
  simp [rate_ne]

theorem independent (d : ℕ) :
    LinearIndependent ℂ (history (d:=d)) := by
  refine Fintype.linearIndependent_iff.mpr fun c h v => ?_
  have q := congrArg (sample v) h
  simp [sample_history] at q
  exact q.resolve_right (entry_ne _ _)

end Example

#print axioms Example.delta
#print axioms Example.deltaRight
#print axioms Example.sample_history
#print axioms Example.entry_ne
#print axioms Example.independent

end YMCS.Torus.WilsonLoop.Time
