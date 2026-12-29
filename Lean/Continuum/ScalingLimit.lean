import DepthComparison

/-! Moving physical parameters. All limits below are for the scalar regulator.
The index and filter need not come from a sequence. -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace YMCS.Descent
open Torus Torus.ObservationGrid Torus.ShortTrace
noncomputable section

variable {ι : Type*} {u : Filter ι} {g R : ℝ} {k : ℤ}
  {f : Period → ℝ} {L : Period}

def dilate (g : ℝ) (L : Period) : Period := fun j => g*L j

/-- A varying bare coupling can be absorbed into the spacing at unit coupling. -/
lemma scaled_excess (v : TrueLimit 1 k f) (hg : 0 < g) (hL : L ∈ sizes)
    {a G : ι → ℝ} {M : ι → Shape} (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < G i)
    (x : Tendsto a u (𝓝 0)) (z : Tendsto G u (𝓝 g))
    (l : Tendsto (fun i => sides (a i) (M i)) u (𝓝 L)) :
    Tendsto (fun i => excess (G i) k (⟨a i,ha i⟩, M i)) u (𝓝 (f (dilate g L))) := by
  let b : ι → Input := fun i => (⟨a i * G i,mul_pos (ha i) (hp i)⟩,M i)
  have d : Tendsto (fun i => sides (a i * G i) (M i)) u (𝓝 (dilate g L)) := by
    refine tendsto_pi_nhds.mpr fun j => (z.mul (tendsto_pi_nhds.mp l j)).congr ?_
    intro i
    simp only [sides]
    ring
  have m : Tendsto b u (approach barePeriods (dilate g L)) := by
    apply tendsto_comap_iff.mpr
    exact (show Tendsto (fun i => a i * G i) u (𝓝 0) by simpa using x.mul z).prodMk_nhds d
  refine ((v _ (fun j => mul_pos hg (hL j))).comp m).congr fun i => ?_
  simp only [Function.comp_def,excess,b,beta,mul_one]

/-- Joint convergence in the positive coupling, reference side and three periods.
Any ties in nearest reference count are included. -/
theorem moving_partition (v : TrueLimit 1 k f) (hg : 0 < g) (hR : 0 < R)
    (hL : L ∈ sizes) {G S : ι → ℝ} (p : ∀ i, 0 < G i)
    (r : ∀ i, Mesh (S i)) (z : Tendsto G u (𝓝 g)) (y : Tendsto S u (𝓝 R))
    (x : Tendsto (fun i => (r i).a) u (𝓝 0))
    (l : Tendsto (fun i => lengths (r i)) u (𝓝 L)) :
    Tendsto (fun i => partition (G i) k (r i)) u
      (𝓝 (change (fun m => f (dilate g m)) R L : ℂ)) := by
  have a : Tendsto (fun i => (r i).a/2) u (𝓝 0) := by simpa using x.div_const 2
  have c : Tendsto (fun i => (r i).a*(r i).ref.val) u (𝓝 R) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun i => S i-(r i).a/2) (h := fun i => S i+(r i).a/2)
      (by simpa using y.sub a) (by simpa using y.add a) (fun i => ?_) (fun i => ?_)
    · linarith only [(abs_le.mp (r i).nearest).1]
    · linarith only [(abs_le.mp (r i).nearest).2]
  have vol : Tendsto (fun i => volumeRatio (r i)) u (𝓝 ((∏ j, L j)/R^3)) :=
    (tendsto_finsetProd (f := fun j i => lengths (r i) j) Finset.univ
      (fun j _ => tendsto_pi_nhds.mp l j)).div (c.pow 3) (pow_ne_zero _ hR.ne')
  have s := scaled_excess v hg hL (M := fun i => (r i).sides) (fun i => (r i).pos) p x z l
  have t := scaled_excess v hg (L := refPeriod R) (fun _ => hR)
    (M := fun i => cube (r i).ref) (fun i => (r i).pos) p x z (tendsto_pi_nhds.mpr fun _ => c)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (s.sub (vol.mul t)).rexp).congr fun i => ?_
  rw [subtract_log (positive_trace k) (p i)]
  exact congrArg (fun t : ℝ => (Real.exp t : ℂ)) (renormalize (G i) k (r i)
    (Bridge.Chart.bulkPrice (ObservationGrid.bare k (beta (G i) (r i).a))))

/-- The excess at g is obtained from the unit-coupling profile by rescaling every side. -/
theorem profile_scale (v : TrueLimit 1 k f) (hg : 0 < g) {q : Period → ℝ}
    (w : Candidate g k q) : Set.EqOn q (fun L => f (dilate g L)) sizes := by
  obtain ⟨_,a,p,_,h⟩ := w
  intro L l
  have d : Tendsto (allSizes a) (boxes a L) (𝓝 (0,L)) := tendsto_comap
  have e := scaled_excess v hg l (a := fun i : ℕ × Shape => a i.1) (M := Prod.snd)
    (G := fun _ => g) (fun i => p i.1) (fun _ => hg) d.fst_nhds tendsto_const_nhds d.snd_nhds
  letI := (h.2 L l).1
  exact tendsto_nhds_unique (h.2 L l).2 e

theorem unit_profile (k : ℤ) :
    ∃ f, ContinuousOn f sizes ∧ TrueLimit 1 k f ∧ Growth f ∧
      ∀ g : ℝ, 0 < g → ∀ q, Candidate g k q →
        ∀ L ∈ sizes, q L = f (dilate g L) := by
  obtain ⟨f,h,v,_⟩ := common_profile k zero_lt_one
  have y := h.1
  obtain ⟨_,_,_,_,r⟩ := h
  exact ⟨f,r.1,v,y,fun _ p _ q _ l => profile_scale v p q l⟩

end
end YMCS.Descent
