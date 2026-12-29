import TorusPressure
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic
noncomputable section

namespace YMCS.Torus
open Filter
open scoped Topology
/-! Construction of actual lattice samples near arbitrary rectangular
periods and arbitrary torus locations, with the same reference rule. -/

lemma count {a L : ℝ} (ha : 0 < a) {B : ℕ} (h : (B:ℝ)*a ≤ L) (hb : 2 ≤ B) :
    ∃ n : ℕ+, B ≤ n.val ∧ |a*n.val - L| ≤ a/2 := by
  let q := L/a+1/2
  have e : (B:ℝ) ≤ q := by
    have g := (le_div_iff₀ ha).mpr h
    unfold q
    linarith
  have hg : B ≤ ⌊q⌋₊ := Nat.le_floor e
  refine ⟨⟨⌊q⌋₊,by omega⟩,hg,?_⟩
  have lo := Nat.floor_le ((Nat.cast_nonneg B).trans e)
  have hi := Nat.lt_floor_add_one q
  have id : q*a = L + a/2 := by unfold q; field_simp
  change |a*↑⌊q⌋₊ - L| ≤ _
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right lo ha.le,
    mul_lt_mul_of_pos_right hi ha,id]

lemma coordinate (x : ℝ) (n : ℕ+) {ε : ℝ} (hn : 1 < (n.val:ℝ)*ε) :
    ∃ i : ZMod n.val, |(i.val:ℝ) / n.val + ⌊x⌋ - x| < ε := by
  have np : (0:ℝ) < n.val := by exact_mod_cast n.property
  let a := Int.fract x*n.val
  have lo := Nat.floor_le (show 0 ≤ a from mul_nonneg (Int.fract_nonneg _) np.le)
  have he : (⌊a⌋₊:ℝ) < n.val := by
    exact lo.trans_lt (mul_lt_of_lt_one_left np (Int.fract_lt_one x))
  have e : ⌊a⌋₊ < n.val := by exact_mod_cast he
  refine ⟨↑⌊a⌋₊,?_⟩
  rw [ZMod.val_natCast_of_lt e, add_sub_assoc, ← neg_sub, ← sub_eq_add_neg, ← Int.fract]
  have eq : (⌊a⌋₊:ℝ)/n.val ≤ Int.fract x := (div_le_iff₀ np).mpr lo
  rw [abs_of_nonpos (sub_nonpos.mpr eq),neg_sub,sub_lt_comm]
  rw [lt_div_iff₀ np]
  have g := Nat.lt_floor_add_one a
  unfold a at g
  linarith

lemma sampling_at {R ε : ℝ} {L : Period} (hR : 0 < R) (hL : L ∈ sizes) (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ r : Mesh R, r.a = a ∧ r.a < ε ∧ dist (lengths r) L < ε ∧
      ∀ i, 1 < ((r.sides i).val:ℝ)*ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  let B := n+2
  have hB : 2 ≤ B := by unfold B; omega
  have bp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
  have lip : 0 < L i := hL i
  have hi₁ : 0 < min R (L i) / B := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi₁)] with a ha ae ab'
  change 0 < a at ha
  change a < ε at ae
  change a < min R (L i)/B at ab'
  have ab := (le_div_iff₀ bp).mp ab'.le
  obtain ⟨m,hm,hm'⟩ := count ha ((mul_comm _ _).trans_le
    (ab.trans (min_le_left _ _))) hB
  have sides (k : Axis) : ∃ m : ℕ+, B ≤ m.val ∧ |a*m.val-L k| ≤ a/2 :=
    count ha ((mul_comm _ _).trans_le (ab.trans
      ((min_le_right _ _).trans (hi k (Finset.mem_univ k))))) hB
  choose N hn₁ hn₂ using sides
  refine ⟨⟨a,ha,N,fun k => hB.trans (hn₁ k),m,hB.trans hm,hm'⟩,rfl,ae,?_,?_⟩
  · rw [dist_pi_lt_iff he]
    intro k
    rw [Real.dist_eq]
    exact (hn₂ k).trans_lt ((half_lt_self ha).trans ae)
  intro k
  have e : (n:ℝ) ≤ (N k).val := by
    exact_mod_cast (show n ≤ (N k).val from (show n ≤ B by unfold B; omega).trans (hn₁ k))
  exact (div_lt_iff₀ he).mp (hn.trans_le e)

lemma sampling {R ε : ℝ} {L : Period} (hR : 0 < R) (hL : L ∈ sizes) (he : 0 < ε) :
    ∃ r : Mesh R, r.a < ε ∧ dist (lengths r) L < ε ∧
      ∀ i, 1 < ((r.sides i).val:ℝ)*ε := by
  obtain ⟨_,r,_,hr⟩ := (sampling_at hR hL he).exists
  exact ⟨r,hr⟩

theorem thermal_samples {R : ℝ} (hR : 0 < R) (L : Period) (hL : L ∈ sizes) :
    (approach (thermalNode (R := R)) L).NeBot := by
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨r,a,b,_⟩ := sampling hR hL he
  refine ⟨r,sub ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt ((abs_of_pos r.pos).trans_lt a) b

theorem field_samples {R : ℝ} (hR : 0 < R) {n : ℕ} (X : Samples n)
    (hX : X ∈ separated n) :
    (approach (fieldNode (R := R)) X).NeBot := by
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨r,a,b,m⟩ := sampling hR (show X.1 ∈ sizes from hX.1) he
  choose p hp using fun j i => coordinate (X.2 j i) (r.sides i) (m i)
  let o : Observation R n := ⟨r,p,fun j i => ⌊X.2 j i⌋⟩
  refine ⟨o,sub ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,Prod.dist_eq]
  refine max_lt ((abs_of_pos r.pos).trans_lt a) (max_lt b ?_)
  refine (dist_pi_lt_iff he).mpr (fun j => (dist_pi_lt_iff he).mpr (fun i => ?_))
  rw [Real.dist_eq]
  exact hp j i


/-- Nearest-cube rounding permits either choice at a tie. -/
theorem relative_volume {R : ℝ} (hR : 0 < R) (L : Period) :
    Tendsto volumeRatio (approach (thermalNode (R := R)) L)
      (𝓝 ((∏ i, L i)/R^3)) := by
  let F := approach (thermalNode (R := R)) L
  have h : Tendsto thermalNode F (𝓝 (0,L)) := tendsto_comap
  have a : Tendsto (fun r : Mesh R => r.a/2) F (𝓝 0) := by
    have e : Tendsto (fun r : Mesh R => r.a) F (𝓝 0) := h.fst_nhds
    simpa using e.div_const 2
  have c : Tendsto (fun r : Mesh R => r.a*r.ref.val) F (𝓝 R) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun r : Mesh R => R-r.a/2) (h := fun r : Mesh R => R+r.a/2)
      (by simpa using a.const_sub R) (by simpa using a.const_add R)
      (fun r => ?_) (fun r => ?_)
    · change R-r.a/2 ≤ r.a*r.ref.val
      linarith only [(abs_le.mp r.nearest).1]
    · change r.a*r.ref.val ≤ R+r.a/2
      linarith only [(abs_le.mp r.nearest).2]
  have l : Tendsto lengths F (𝓝 L) := h.snd_nhds
  exact (tendsto_finsetProd (f := fun i r => lengths r i) Finset.univ (fun i _ =>
    (tendsto_pi_nhds.mp l) i)).div (c.pow 3) (pow_ne_zero _ hR.ne')

/-- The two analytic returns needed after extending to arbitrary meshes
and moving arguments. No assumptions on density of the sampling grids,
volume ratios or continuity of an unknown limiting function. -/
theorem sampled_limit {R g₂ : ℝ} {k : ℤ} (hR : 0 < R) (hg : 0 < g₂)
    (h : PositiveTrace k)
    (traces : ∀ L ∈ sizes, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ j, Nonempty (Pressure.Pair (approach (thermalNode (R := R)) L)
        (physicalLog g₂ k) (referenceLog g₂ k) volumeRatio (δ j)))
    (fields : ∀ n (p : Fin n → Label), ∀ X ∈ separated n,
      ∃ (v : ℕ → Observation R n → ℂ) (w : ℕ → ℂ) (δ : ℕ → ℝ),
        Tendsto δ atTop (𝓝 0) ∧
        (∀ᶠ j in atTop, ∀ᶠ o in approach fieldNode X, dist (reading g₂ k p o) (v j o) ≤ δ j) ∧
        (∀ᶠ j in atTop, Tendsto (v j) (approach fieldNode X) (𝓝 (w j)))) :
    FixedTorusLimit g₂ k R :=
  calibrated_limit h hg
    (fun L hL => ⟨thermal_samples hR L hL, ⟨_,relative_volume hR L⟩, traces L hL⟩)
    (fun n p X hX => ⟨field_samples hR X hX, fields n p X hX⟩)

end YMCS.Torus
end
