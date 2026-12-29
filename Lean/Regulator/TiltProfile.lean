import TiltSpin
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open Vertices Gibbs MeasureTheory
variable {ι J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {V : Input ι α E ℂ} {P : Parameters} {v : α → ℂ}
  {N b : ℝ} {A : Conditioning.Cover ι J N} {z w : ℂ}
variable [Fintype ι] [LinearOrder ι]
open Finset
variable [NormedSpace ℝ E]

def profile (V : Input ι α E ℂ) (P : Parameters) (v : α → ℂ) (x : ι → E) :=
  PatchLaw.exponent V P univ v (fun i => squash (P.δ/P.t) (x i))

lemma profile_cont (t : Local V P v A b) (c : Coordinates V) :
    Continuous (profile V P v) := by
  let W (x : ι → E) (i : ι) := squash (P.δ/P.t) (x i)
  have r := zero_lt_one.trans_le (radius_one P)
  have f (a : α) : Continuous (fun x => oneTerm V P v (W x) a) := by
    have z (x i) : Input.clip P (W x i) = W x i :=
      if_pos (by simpa using squash_in r (x i))
    simp only [oneTerm,Input.term,z]
    have e (j) : Continuous (fun x => V.coord a j (W x (V.loc a j))) :=
      (c.cont a j).comp ((squash_cont r).comp (continuous_apply _))
    fun_prop
  have u := continuous_tsum f (CountableRows.fixed V P t.row)
    (fun a x => t.dominate a (W x))
  have eq : profile V P v = fun x => ∑' a, oneTerm V P v (W x) a := by
    funext x
    simp [profile,PatchLaw.exponent,oneTerm,W]
  rw [eq]
  exact u

lemma profile_value {x : ι → E} (h : x ∈ box ι (P.δ/P.t)) :
    profile V P v x = PatchLaw.exponent V P univ v x := by
  rw [profile,show (fun i => squash (P.δ/P.t) (x i)) = x from
    funext fun i => squash_eq (zero_lt_one.trans_le (radius_one P)) (h i)]

lemma profile_zero : profile V P v 0 = 0 := by
  have h : (0 : ι → E) ∈ box ι (P.δ/P.t) := fun _ => by
    simpa using (zero_le_one.trans (radius_one P))
  rw [profile_value h,PatchLaw.exponent]
  refine (tsum_congr (g := fun _ : α => (0 : ℂ)) ?_).trans tsum_zero
  intro a
  have e : Input.clip P (0:E) = 0 := by simp [Input.clip]
  have y : V.coord a ⟨0,V.count a⟩ 0 = 0 := by
    simpa using V.unit a ⟨0,V.count a⟩ 0
  have z : (∏ j, V.coord a j (Input.clip P (0:E))) = 0 :=
    prod_eq_zero (mem_univ ⟨0,V.count a⟩) (by rw [e,y])
  simp [Input.term,z]

end TiltDisk
end YMCS.SignedCover
end
