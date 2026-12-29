import LevelMesh
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

lemma single_sample (u : MeshSpectrum f) (p : f 1 < 0) (i : ℕ) :
    ∃ z, PositiveSum z ∧ z (i+1) < 1 ∧
      ∀ n : ℕ, 0 < n → n ≤ (i+1)^2 →
       dist (z n) (exp (f (scaleTime i n))) ≤ 1/((i:ℝ)+1) := by
  have d : Moments (fun n => exp (f (scaleTime i n))) := by
    have h := u (1/((i:ℝ)+1)) (by positivity) 0
    simpa only [scaleTime,mul_zero,sub_zero,mul_one_div] using h
  obtain ⟨Z,w,h⟩ := d
  have e : exp (f (scaleTime i (i+1))) < 1 := by
    rw [scaleTime,Nat.cast_add,Nat.cast_one,div_self (by positivity),exp_lt_one_iff]
    exact p
  have a := (h (i+1) (by omega)).eventually (gt_mem_nhds e)
  have b : ∀ᶠ k in atTop, ∀ n ∈ Icc 1 ((i+1)^2),
      dist (Z k n) (exp (f (scaleTime i n))) < 1/((i:ℝ)+1) :=
    (eventually_all_finset _).mpr fun n t =>
      Metric.tendsto_nhds.mp (h n (mem_Icc.mp t).1) _ (by positivity)
  obtain ⟨k,c,l⟩ := (a.and b).exists
  exact ⟨_,w k,c,fun n x y => (l n (mem_Icc.mpr ⟨x,y⟩)).le⟩

theorem MeshSpectrum.frame (u : MeshSpectrum f) (p : f 1 < 0) (i : ℕ) :
    ∃ X, Frame f i X := by
  obtain ⟨z,q,w,k⟩ := single_sample u p i
  obtain ⟨Y,b⟩ := q.padded
  refine ⟨fun j => Y j^(i+1),fun j => pow_nonneg (b.1 j) _,
    fun j => (b.rank (i+1) (by omega) j).trans w.le,?_,?_⟩
  · intro j n e
    exact pow_le_pow_left₀ (b.1 n) (b.2.1 e) _
  intro n h v
  have s : HasSum (fun j => (Y j^(i+1))^scaleTime i n) (z n) := by
    simp only [fun j => mesh_rank (b.1 j) i n]
    exact b.2.2 n h
  exact ⟨s.summable,by rw [s.tsum_eq]; exact k _ h v⟩

end
end YMCS.Torus.ShortTrace
