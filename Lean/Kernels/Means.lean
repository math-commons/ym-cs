import Rolls
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}

open YM.Lattice (wrap Cover posDir)
open YM.Next.Free (Flight)
open YM.RG (KernelChoices)

def path4 (u : form 1 n) (i : YM.Axis) (m : ℕ) (X : Big n) :=
  integralLink X (List.replicate m (posDir i)) u

def path3 (u : Angle M) (i : Axis) (m : ℕ) (x : Site M) :=
  path (Prediction.d M) u x (segment i m)

lemma walkFour (u : form 1 n) (i : YM.Axis) (m : ℕ) (X : Big n) :
    path4 u i (m+1) X = u (X,coord i) + path4 u i m (X+YM.Lattice.step i) := by
  unfold path4; rw [List.replicate_succ]; rfl

lemma walkThree (u : Angle M) (i : Axis) (m : ℕ) (x : Site M) :
    path3 u i (m+1) x = u x i + path3 u i m (x+Prediction.d M i) := by
  unfold path3 TreeQuotient.segment; rw [List.replicate_succ]; rfl

lemma timePath (h : Fits M n) (a : Angle M) (m : ℕ) (X : Big n) :
    path4 (up h a) 0 m X = 0 := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih => rw [walkFour,up_zero,ih,add_zero]

lemma pathUp (h : Fits M n) (a : Angle M) (i : Axis) (m : ℕ) (X : Big n) :
    path4 (up h a) i.succ m X = (path3 a i m (proj h X)).re := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih => rw [walkFour,walkThree,up_space,ih,map_add,spatial,Complex.add_re]

lemma pathDown (h : Fits M n) (u : form 1 n) (i : Axis) (m : ℕ) (x : Site M) :
    path3 (down h u) i m x = ↑(reduce h (path4 u i.succ m) x) := by
  induction m generalizing x with
  | zero =>
    change (0:ℂ) = ↑(avg (fun _ : Fiber h x => (0:ℝ)))
    rw [avg_const,Complex.ofReal_zero]
  | succ m ih =>
    have e : reduce h (path4 u i.succ (m+1)) x = reduce h (fun X => u (X,coord i.succ)) x
        + reduce h (path4 u i.succ m) (x+Prediction.d M i) := by
      rw [← spatial h i, ← translated]
      simp only [reduce,avg,walkFour,sum_add_distrib,mul_add]
    rw [walkThree,ih,e,Complex.ofReal_add]; rfl

def stepData (P : Flight 4 4) (k : KernelChoices) (n : ℕ+) : YM.RG.StepData n (n*P.L) :=
  P.visit k rfl

lemma meanAt (P : Flight 4 4) (k : KernelChoices) (u : form 1 (n*P.L)) (X : Big n)
    (i : YM.Axis) : (mean (stepData P k n) *ᵥ u) (X,coord i) =
    avg (fun p : Draw P.L => path4 u i P.L.val
      (wrap _ (rollSum P.odd p) + (ratio n P.L).embed X)) := by
  rw [← coord_map]
  simp only [mean,LinearMap.toMatrix'_mulVec, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply,Equiv.symm_apply_apply,smul_eq_mul]
  let g (z : Cover) := path4 u i P.L.val (wrap _ z + (ratio n P.L).embed X)
  exact (rollAvg P.patch g).trans (avg_equiv (power P.odd).symm
    (fun z => g (∑ j, (z j).val)) (fun p => g (rollSum P.odd p)) (by
      intro z; unfold rollSum; rw [Equiv.apply_symm_apply]))

lemma straightAt (l : ℕ+) (a : Angle (fine l M)) (x : Site M) (i : Axis) :
    (grid l M).straight a x i =
    ↑((Fintype.card (Seeds l) : ℝ)⁻¹) * ∑ r : Seeds l,
      path3 a i l.val (start l x + offset (Prediction.d (fine l M)) (walks l r)) := by
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_sum]
  rfl

lemma downMean (P : Flight 4 4) (k : KernelChoices) (h : Fits M n) (u : form 1 (n*P.L)) :
    down h (mean (stepData P k n) *ᵥ u) = (grid P.L M).straight (down (bigger P.L h) u) := by
  funext x i
  let g := path4 u i.succ P.L.val
  let w (r : Seeds P.L) := start P.L x + offset (Prediction.d (fine P.L M)) (walks P.L r)
  have part (p : Seeds P.L × Rest P.L) :
      avg (fun X : Fiber h x => avg (fun t : Fin P.L.val =>
        g (wrap _ (rollSum P.odd (p,t)) + (ratio n P.L).embed X.val))) =
        reduce (bigger P.L h) g (w p.1) := by
    let z := wrap (n*P.L) (rollSum P.odd (p,⟨0,P.L.property⟩))
    have e : proj (bigger P.L h) z = offset (Prediction.d _) (walks P.L p.1) :=
      spatialShift _ _ _
    have b (t : Fin P.L.val) :
        wrap (n*P.L) (rollSum P.odd (p,t)) = z + t.val • YM.Lattice.step 0 := by
      rw [timeShift,map_add,map_nsmul,YM.Lattice.wrap_step]
    simp only [b,add_right_comm z (_ • _)]
    rw [along, e]
  rw [straightAt]
  simp only [pathDown,← Complex.ofReal_sum,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  change avg (fun X : Fiber h x => (mean (stepData P k n) *ᵥ u) (X.val,coord i.succ)) =
    avg (fun r : Seeds P.L => reduce (bigger P.L h) g (w r))
  simp_rw [meanAt P k u _ i.succ]
  let q := fun X : Fiber h x => fun p : Seeds P.L × Rest P.L =>
    avg (fun t : Fin P.L.val => g (wrap _ (rollSum P.odd (p,t)) + (ratio n P.L).embed X.val))
  refine Eq.trans (congrArg avg (funext (fun X : Fiber h x => avg_pair
    (fun p : Draw P.L => g (wrap _ (rollSum P.odd p) + (ratio n P.L).embed X.val))))) ?_
  rw [avg_swap q]
  simp only [q,part]
  rw [avg_pair]
  simp only [avg_const]
lemma upMean (P : Flight 4 4) (k : KernelChoices) (h : Fits M n) (a : Angle (fine P.L M)) :
    mean (stepData P k n) *ᵥ up (bigger P.L h) a = up h ((grid P.L M).straight a) := by
  funext ⟨X,i⟩
  obtain ⟨i,rfl⟩ := axisEquiv.surjective i
  rw [coord_map,meanAt]
  cases i using Fin.cases with
  | zero => simp only [timePath,avg_const,up_zero]
  | succ i =>
    have e (p : Draw P.L) : proj (bigger P.L h)
        (wrap _ (rollSum P.odd p) + (ratio n P.L).embed X) =
        start P.L (proj h X) + offset (Prediction.d _) (walks P.L p.1.1) := by
      rw [map_add,spatialShift,commute h,add_comm]
    simp only [pathUp,e,up_space,straightAt,Complex.re_ofReal_mul,Complex.re_sum]
    rw [avg_pair]
    simp only [avg_const]
    rw [avg_pair]
    simp only [avg_const]
    rfl

end YMCS.Descent
