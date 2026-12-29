import ShiftTerms
import FoldDisk

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

namespace Datum
variable (x : Datum) (τ : ℝ)
variable {a : Mode x.grid}

theorem principal_root (g : Along a x.dir z) :
    ∃ p ∈ fiber x.n (x.q+a), ∀ i, u (x.v z i) = u (momenta p i) := by
  obtain ⟨b,e,f⟩ := g.root x.n
  obtain ⟨p,hp,h⟩ := mem_image.mp (central_mem x.n x.q)
  refine ⟨p+b,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [fold_add,(mem_filter.mp hp).2,(mem_filter.mp e).2]
  intro i
  rw [v,← h]
  exact shift_char x.q f hp i

lemma mass_ne (g : Along a x.dir z) (h : x.q+a ≠ 0) : x.mass z ≠ 0 := by
  obtain ⟨p,hp,e⟩ := x.principal_root g
  rw [mass_eq,omega_char e,laplacian]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast x.n.pos.ne'))
    (by exact_mod_cast (momentum_pos (fiber_ne h hp)).ne')

lemma principal_pow (g : Along a x.dir z) (i : Axis) :
    u (x.v z i)^x.n.val = (x.q+a) (Prediction.d x.grid i) := by
  obtain ⟨p,hp,e⟩ := x.principal_root g
  rw [e,character,← folded,(mem_filter.mp hp).2]

lemma pos_mesh (g : Along a x.dir z) (i : Axis) :
    x.posK z i = Schur.k (x.q+a) i := by
  rw [posK,principal_pow x g]
  rfl

lemma neg_mesh (g : Along a x.dir z) (i : Axis) :
    x.negK z i = conj (Schur.k (x.q+a) i) := by
  have d : u (-x.v z i) = conj (u (x.v z i)) := by
    obtain ⟨p,_,e⟩ := x.principal_root g
    rw [neg_char (e i),e]
    simp [momenta,u,← Complex.exp_conj]
  rw [negK,d,← map_pow,principal_pow x g,Schur.k,diffSymbol,map_sub,map_one]

theorem tile_mesh (g : Along a x.dir z) (i : Axis) :
    x.tile z i * x.ratio z i = (Complex.normSq (Schur.k (x.q+a) i):ℂ) := by
  rw [tile_eq,pos_mesh x g,neg_mesh x g,Complex.mul_conj]

end Datum
end
end YMCS.Torus.Schur.Window
