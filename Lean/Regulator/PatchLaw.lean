import PatchIdentity
import Masked

/-!
Product measures on boxes of different sizes agree on identified
coordinates. Apply this to the mask ratios of each restricted exponent.
-/

namespace YMCS.PatchLaw
open MeasureTheory ProbabilityTheory Occurrence RootSplit Vertices CountableRows Masked Finset
noncomputable section
variable {ι κ E α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace E]
    (p : κ ↪ ι)

theorem project (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun X i => X (p i))
      (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : κ => ν) where
  measurable := measurable_pi_iff.mpr fun i => measurable_pi_apply (p i)
  map_eq := by
    let f (i : ι) (X : ι → E) := X i
    let M := Measure.pi fun _ : ι => ν
    have ind : iIndepFun f M := iIndepFun_pi
      (μ := fun _ : ι => ν) (X := fun _ => id) (fun _ => aemeasurable_id)
    have h (i : κ) : M.map (f (p i)) = ν :=
      (measurePreserving_eval (fun _ : ι => ν) (p i)).map_eq
    have eq := (ind.precomp p.injective).map_fun_eq_pi_map
      (fun i => (measurable_pi_apply (p i)).aemeasurable)
    refine eq.trans ?_
    exact congrArg (fun m : κ → Measure E => Measure.pi m) (funext h)

variable [LinearOrder ι] [NormedAddCommGroup E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]

def exponent (A : Finset ι) (v : α → ℂ) (X : ι → E) :=
  ∑' a, if V.S a ⊆ A then v a * V.term P X a else 0

omit [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meas [Countable α] (A : Finset ι) (v : α → ℂ) :
    Measurable (exponent V P A v) := by
  unfold exponent
  refine Measurable.tsum (f := fun a X =>
    if V.S a ⊆ A then v a * V.term P X a else 0) ?_
  intro a
  by_cases h : V.S a ⊆ A
  · simp only [if_pos h,Input.term]
    exact measurable_const.mul ((measurable_const.mul
      (univ.measurable_prod fun j _ =>
      (V.meas a j).comp ((Input.clip_meas P).comp (measurable_pi_apply (V.loc a j))))).smul
        measurable_const)
  simp only [if_neg h]
  exact measurable_const

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem off (v : α → ℂ) (kept : ∀ i, v i ≠ 0 → V.S i ⊆ univ.map p)
    (x : κ) (y : ι) (out : y ∉ univ.map p) (A : Finset ι) :
    delta (fun B => actual V P μ B v) (p x) A =
      delta (fun B => actual V P μ B v) (p x) (A.erase y) := by
  have ignore (B : Finset ι) : actual V P μ (B.erase y) v = actual V P μ B v := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun X => ?_
    dsimp only
    congr 1
    apply tsum_congr
    intro i
    by_cases z : v i = 0
    · simp [z]
    have o : y ∉ V.S i := fun hi => out (kept i z hi)
    simp [subset_erase,o]
  have eq : (A.erase y).erase (p x) = (A.erase (p x)).erase y := by
    ext
    simp only [mem_erase]
    tauto
  rw [delta,delta,eq,ignore,ignore]

theorem integrate (v : α → ℂ) (A : Finset ι) (f : (κ → E) → ℂ)
    (mf : Measurable f) (same : ∀ X, exponent V P A v X = f (fun i => X (p i))) :
    actual V P μ A v =
      ∫ X, Complex.exp (f X) ∂Conditioned.product μ (P.δ/P.t) := by
  letI := Conditioned.prob μ (div_pos (P.tp.trans_le P.td) P.tp)
  have pr := project p (Conditioned.law μ (P.δ/P.t))
  change (∫ X, Complex.exp (exponent V P A v X) ∂_) = _
  have h := integral_map (μ := Measure.pi fun _ : ι => Conditioned.law μ (P.δ/P.t))
    pr.measurable.aemeasurable
    (Complex.continuous_exp.measurable.comp mf).aestronglyMeasurable
  rw [pr.map_eq] at h
  simpa only [Conditioned.product,same,Function.comp_apply] using h.symm

variable {ι' α' : Type*} [Fintype ι'] [LinearOrder ι'] [DecidableEq κ]
    (q : κ ↪ ι') (W : Input ι' α' E ℂ) [Countable α] [Countable α']

theorem patch (dim : Module.finrank ℝ E = 3) (row : Row V P) (row' : Row W P)
    (slack : P.t < P.u) (v : α → ℂ) (w : α' → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (kept : ∀ i, v i ≠ 0 → V.S i ⊆ univ.map p)
    (kept' : ∀ i, w i ≠ 0 → W.S i ⊆ univ.map q)
    (x : κ)
    (matchOn : ∀ (U : Finset κ) X Y, (∀ i, X (p i) = Y (q i)) →
      exponent V P (U.map p) v X = exponent W P (U.map q) w Y) :
    part (parts V P μ v) (p x) = part (parts W P μ w) (q x) := by
  refine PatchIdentity.equal (data V P μ dim row slack v hv) p
    (data W P μ dim row' slack w hw) q x (off p V P μ v kept x) (off q W P μ w kept' x) ?_
  intro U
  letI : Nonempty κ := ⟨x⟩
  let embed (X : κ → E) (j : ι) := X (Function.invFun p j)
  let embed' (X : κ → E) (j : ι') := X (Function.invFun q j)
  let f := exponent V P (U.map p) v ∘ embed
  have mf : Measurable f := (meas V P _ v).comp
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (Function.invFun p i))
  have right (Y : ι' → E) : exponent W P (U.map q) w Y = f (fun i => Y (q i)) := by
    exact (matchOn U _ Y (fun i => by simp [embed,Function.leftInverse_invFun p.injective i])).symm
  have left (X : ι → E) : exponent V P (U.map p) v X = f (fun i => X (p i)) := by
    let Y := embed' (fun i => X (p i))
    have eq (i : κ) : X (p i) = Y (q i) := by
      simp only [Y,embed',Function.leftInverse_invFun q.injective i]
    rw [matchOn U X Y eq,right,← funext eq]
  rw [integrate p V P μ v _ f mf left,integrate q W P μ w _ f mf right]

end
end YMCS.PatchLaw
