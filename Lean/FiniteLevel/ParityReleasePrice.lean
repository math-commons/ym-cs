import ParityResponseCutoff
/-!
# One monomial controlling the entire conditioning price
-/
set_option autoImplicit false
noncomputable section
open Real
namespace YMCS.Conditioned
variable {e d H X U V Z K z : ℝ}

theorem response_majorant
    (he : 0 ≤ e) (hd : 0 ≤ d)
    (hx : 0 ≤ X) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hp : 0 ≤ z) (hs : z ≤ 1) (a : 1 ≤ K)
    (g : d ≤ K) (b : H ≤ K) (c : X ≤ z*K) (f : U ≤ z*K)
    (h : V ≤ z*K) (i : Z ≤ z*K) :
    responseCost e d H X X U V V Z ≤ 37 * e * z * K^6 := by
  have k := zero_le_one.trans a
  have x := c.trans (mul_le_of_le_one_left k hs)
  have v := h.trans (mul_le_of_le_one_left k hs)
  have o := pow_le_pow_right₀ a (show 4 ≤ 6 by decide)
  have w := pow_le_pow_right₀ a (show 2 ≤ 6 by decide)
  unfold responseCost
  calc
    _ ≤ e * (24*(K*(z*K)*K)*K^3 + 4*(K*(z*K) + (z*K)*K + (z*K)*K)*K^2 + z*K*K) := by
      gcongr
    _ = e * z * (24*K^6 + 12*K^4 + K^2) := by ring
    _ ≤ e * z * (24*K^6 + 12*K^6 + K^6) := by gcongr
    _ = _ := by ring

#print axioms response_majorant
end YMCS.Conditioned
end
