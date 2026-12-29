import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded waiting time for a quotient of two powers to hit an open interval.
The waiting time may depend on the interval, but not on the starting exponent. -/
set_option autoImplicit false
open Set Filter Real
namespace YMCS.Depth

lemma circle_hits {p a : ℝ} (hp : 0 < p) (irr : Irrational (a / p))
    {U : Set (AddCircle p)} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ K : ℕ, ∀ j : ℕ, ∃ i : ℕ, j ≤ i ∧ i ≤ j + K ∧ i • (a : AddCircle p) ∈ U := by
  letI : Fact (0 < p) := ⟨hp⟩
  let A := (a : AddCircle p)
  let V := fun n : ℤ => (fun x : AddCircle p => x + n • A) ⁻¹' U
  have vo : ∀ n, IsOpen (V n) := fun n =>
    op.preimage (continuous_id.add continuous_const)
  have cv : univ ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨u,hu⟩ := ne
    have nonempty : ((fun y => x + y) ⁻¹' U).Nonempty :=
      ⟨u - x,by simpa [mem_preimage] using hu⟩
    obtain ⟨n,hn⟩ := (AddCircle.denseRange_zsmul_coe_iff.mpr irr).exists_mem_open
      (op.preimage (continuous_const.add continuous_id)) nonempty
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V vo cv
  let b := s.sup Int.natAbs
  refine ⟨b+b,fun j => ?_⟩
  obtain ⟨n,h⟩ := mem_iUnion.mp (hs (mem_univ ((j+b) • A)))
  obtain ⟨hn,f⟩ := mem_iUnion.mp h
  have nn : n.natAbs ≤ b := Finset.le_sup hn
  let i := ((j:ℤ) + b + n).toNat
  have e : (i:ℤ) = ↑(j+b : ℕ) + n := by dsimp [i]; omega
  refine ⟨i,by omega,by omega,?_⟩
  change i • A ∈ U
  rw [← natCast_zsmul A i,e,add_zsmul,natCast_zsmul]
  exact f

theorem log_hits {p a x y : ℝ} (hp : 0 < p) (ha : 0 < a) (irr : Irrational (a / p))
    (xy : x < y) :
    ∃ K J : ℕ, ∀ j : ℕ, J ≤ j → ∃ i d : ℕ, j ≤ i ∧ i ≤ j + K ∧
      x < i*a - d*p ∧ i*a - d*p < y := by
  let U := (fun u : ℝ => (u : AddCircle p)) '' Ioo x y
  have op : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨K,w⟩ := circle_hits hp irr op ((nonempty_Ioo.mpr xy).image _)
  obtain ⟨J,g⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually (eventually_ge_atTop y))
  refine ⟨K,J,fun j hj => ?_⟩
  obtain ⟨i,u,v,z,hz,e⟩ := w j
  change (z : AddCircle p) = i • (a : AddCircle p) at e
  have t : ((i*a-z : ℝ) : AddCircle p) = 0 := by
    rw [AddCircle.coe_sub,e,← nsmul_eq_mul,AddCircle.coe_nsmul,sub_self]
  obtain ⟨d,hd⟩ := (AddCircle.coe_eq_zero_iff p).mp t
  rw [zsmul_eq_mul] at hd
  have m : (0:ℝ) < d*p := by linarith [g i (hj.trans u),hz.2]
  have nd : 0 ≤ d := by exact_mod_cast (pos_of_mul_pos_left m hp.le).le
  refine ⟨i,d.toNat,u,v,?_⟩
  rw [show (d.toNat:ℝ) = d by exact_mod_cast Int.toNat_of_nonneg nd,hd,sub_sub_cancel]
  exact hz

theorem power_hits {l m x y : ℝ} (hl : 1 < l) (hm : 1 < m)
    (irr : Irrational (log m / log l)) (hx : 0 < x) (xy : x < y) :
    ∃ K J : ℕ, ∀ j : ℕ, J ≤ j → ∃ i d : ℕ, j ≤ i ∧ i ≤ j+K ∧ m^i/l^d ∈ Ioo x y := by
  obtain ⟨K,J,h⟩ := log_hits (log_pos hl) (log_pos hm) irr (log_lt_log hx xy)
  refine ⟨K,J,fun j hj => ?_⟩
  obtain ⟨i,d,b,c,u,v⟩ := h j hj
  have p := zero_lt_one.trans hl
  have q := zero_lt_one.trans hm
  have r : 0 < m^i/l^d := by positivity
  refine ⟨i,d,b,c,?_⟩
  rw [mem_Ioo,← log_lt_log_iff hx r,← log_lt_log_iff r (hx.trans xy),
    log_div (by positivity) (by positivity),log_pow,log_pow]
  exact ⟨u,v⟩

end YMCS.Depth
