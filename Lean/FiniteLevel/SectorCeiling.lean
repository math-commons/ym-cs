import SectorCooling
/-!
# Partial coverage enters the conditional rank test linearly after cooling
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open CapSignal
variable {l n m r M : ℕ} {C : ℝ} {P : Period → ℝ}
variable {s : ℕ} {a v : ℝ}

theorem sectorTest.linear (u : sectorTest l r a v) (p : 0 < a) (q : 0 < v)
    (o : 0 < s) (e : (r:ℝ) < (s+1:ℝ)*(v*a)) :
    ThermalBound.Scalar l s := by
  have va := mul_pos q p
  obtain ⟨B,t,h⟩ := exists_between ((div_lt_iff₀ va).mpr e)
  have bp : 0 < B := lt_of_le_of_lt (by positivity) t
  obtain ⟨C,j,y⟩ := exists_between h
  have c := bp.trans j
  have b : 0 < 1/B := by positivity
  have h₁ : (r:ℝ)*(1/B) < v*a := by
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ bp,mul_comm (v*a)]
    exact (div_lt_iff₀ va).mp t
  have h₂ : 1 < (1/B)*C := by rw [one_div,lt_inv_mul_iff₀ bp]; simpa using j
  obtain ⟨d,a₀⟩ := finite_depth h₂
  have rep : ∃ᶠ n in atTop, ∃ i : Fin (d+1), ∃ m,
      ∃ᶠ j in atTop, chilled l n m j i.val C := by
    apply u.mono
    rintro n ⟨m,g⟩
    have z : ∃ᶠ j in atTop, ∃ i : Fin (d+1), chilled l n m j i.val C := by
      apply (g.and_eventually (part_positive _ (grid_even m) l n 1)).mono
      rintro j ⟨⟨I,f,k,x,x',m₀,m₁,F,H,w⟩,e₀⟩
      obtain ⟨i,f₀,u₀⟩ := cool_sectors n m j H p q b h₁ c a₀ e₀ w
      exact ⟨⟨i,by omega⟩,u₀⟩
    obtain ⟨i,w⟩ := frequently_exists.mp z
    exact ⟨i,m,w⟩
  obtain ⟨i,w⟩ := frequently_exists.mp rep
  exact rank_at_multiple o y w

#print axioms sectorTest.linear

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
