import CoolPurity
/-!
# A wall share above the reciprocal of the next integer gives the full rank ceiling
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
variable {b : ℝ}

theorem fixed_multiple (p : 0 < b) (c : 0 < C) (y : 1 < b*C) (u : frequentWalls l b) :
    ∃ i : ℕ, ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop, chilled l n m j i C := by
  obtain ⟨d,t⟩ := finite_depth y
  have step : ∃ᶠ n in atTop, ∃ i : Fin (d+1), ∃ m,
      ∃ᶠ j in atTop, chilled l n m j i.val C := by
    apply u.mono
    rintro n ⟨m,z⟩
    have a : ∃ᶠ j in atTop, ∃ i : Fin (d+1), chilled l n m j i.val C := by
      apply z.mono
      intro j h
      obtain ⟨i,f,w⟩ := cool_wall n m j p c t h
      exact ⟨⟨i,by omega⟩,w⟩
    obtain ⟨i,w⟩ := frequently_exists.mp a
    exact ⟨i,m,w⟩
  obtain ⟨i,z⟩ := frequently_exists.mp step
  exact ⟨i.val,z⟩

theorem rank_at_multiple {i : ℕ} (o : 0 < r) (q : C < (r:ℝ)+1)
    (u : ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop, chilled l n m j i C) :
    ThermalBound.Scalar l r := by
  obtain ⟨D,h⟩ := (Thin.enough o).exists
  have a := stretch_zero (by positivity : 0 < 2^i)
  obtain ⟨n,⟨m,w⟩,e,v⟩ := (u.and_eventually
    ((a.eventually Thin.short).and (((Thin.cap_limit r D).comp a).eventually
      (lt_mem_nhds q)))).exists
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have x : C < ((r:ℝ)+1)*(1-(D*stretch (2^i) n)^2) := v
  have y := Thin.reaches h p one_pos (stretch_pos (by positivity : 0 < 2^i) n)
    e.2 x.le ⟨_,scale_pos (regularGrid m) n,later_read w p⟩
  exact (AlongTime.Window.standard_iff (l:=l) (r:=r) p).mp y

theorem frequentWalls.linear (u : frequentWalls l b) (o : 0 < r)
    (v : 1/((r:ℝ)+1) < b) : ThermalBound.Scalar l r := by
  have p : 0 < b := lt_trans (by positivity) v
  have y : 1/b < (r:ℝ)+1 := by
    rw [div_lt_iff₀ p,mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < (r:ℝ)+1)).mp v
  obtain ⟨C,c,q⟩ := exists_between y
  have z : 1 < b*C := by rw [mul_comm]; exact (div_lt_iff₀ p).mp c
  obtain ⟨i,a⟩ := fixed_multiple p (lt_trans (by positivity) c) z u
  exact rank_at_multiple o q a

#print axioms fixed_multiple
#print axioms rank_at_multiple
#print axioms frequentWalls.linear

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
