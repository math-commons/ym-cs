import AxisSpectrum
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}

/-- The same half-box is read along any of the three axes. The
previously lengthened sides are also used on the two half slices. -/
structure BoxSpectrum (h x z w : ℝ) where
  r : ℝ
  s : ℝ
  t : ℝ
  first : ℝ
  second : ℝ
  narrow : ℝ
  thin : ℝ
  once : AxisSpectrum h x first r
  twice : AxisSpectrum narrow first second s
  last : AxisSpectrum thin second z t
  cross₁ : ∃ k, Nonempty (AxisSpectrum k h narrow r)
  cross₂ : ∃ k, Nonempty (AxisSpectrum k narrow thin s)
  volume : w = r*s*t

variable {h x z w c : ℝ}

namespace BoxSpectrum

lemma rescale {u b r d f : ℝ} (v : AxisSpectrum f b u r)
    (a : 0 < b) (j : 0 < d) :
    0 < u ∧ 2*(log b/d)-2*(log f/d) ≤ log u/(d*r) ∧
    log u/(d*r) ≤ log b/d := by
  obtain ⟨_,p,l,k⟩ := v.stretch a
  rw [mul_comm d r,← div_div]
  refine ⟨p,?_,div_le_div_of_nonneg_right k j.le⟩
  exact (le_of_eq (by ring : 2*(log b/d)-2*(log f/d) = (2*log b-2*log f)/d)).trans
    (div_le_div_of_nonneg_right l j.le)

theorem control (m : BoxSpectrum h x z w) (b : 0 < x) :
    0 < z ∧ 0 < w ∧ log x - 7*(2*log h-log x) ≤ log z/w ∧ log z/w ≤ log x := by
  obtain ⟨k,⟨v⟩⟩ := m.cross₁
  obtain ⟨l,⟨u⟩⟩ := m.cross₂
  have r := zero_lt_one.trans_le m.once.grow
  have s := zero_lt_one.trans_le m.twice.grow
  have t := zero_lt_one.trans_le m.last.grow
  obtain ⟨d,j,α,β⟩ := m.once.stretch b
  obtain ⟨_,n,_,δ⟩ := v.stretch d
  obtain ⟨_,_,ε⟩ := rescale u n r
  obtain ⟨a,γ,η⟩ := rescale m.twice j r
  obtain ⟨o,p,q⟩ := rescale m.last a (mul_pos r s)
  rw [m.volume]
  exact ⟨o,by positivity,by linarith only [α,δ,ε,γ,p],q.trans (η.trans β)⟩

theorem power (m : BoxSpectrum h x z w) (b : 0 < x) : z ≤ x^w := by
  obtain ⟨a,p,_,u⟩ := m.control b
  apply (log_le_log_iff a (rpow_pos_of_pos b w)).mp
  rw [log_rpow b,mul_comm]
  exact (div_le_iff₀ p).mp u

theorem price (m : BoxSpectrum h x z w) (b : 0 < x) (d : 2*log h-log x ≤ c) :
    exp (-(7*w*c))*x^w ≤ z := by
  obtain ⟨a,p,v,_⟩ := m.control b
  apply (log_le_log_iff (mul_pos (exp_pos _) (rpow_pos_of_pos b _)) a).mp
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos b _).ne',log_exp,log_rpow b]
  have j := (le_div_iff₀ p).mp v
  linarith only [j,mul_le_mul_of_nonneg_left d p.le]

end BoxSpectrum

end
end YMCS.Torus.Vacuum.Forest
