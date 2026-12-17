module

public import Bidual.Base

@[expose] public section

/-! A finite-coordinate form of weak-star density, proved by separation. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma finite_coordinate (z : D (D E)) (N : ℕ) (f : Fin N → D E)
    (L : D (Fin N → ℝ)) :
    z (L.comp (ContinuousLinearMap.pi f)) = L (fun i => z (f i)) := by
  let c : Fin N → ℝ := fun i => L (Pi.single i (1 : ℝ))
  have expL (a : Fin N → ℝ) : L a = ∑ i, c i * a i := by
    calc
      L a = L (∑ i, Pi.single i (a i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : Pi.single i (a i) = a i • (Pi.single i (1 : ℝ) : Fin N → ℝ) := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        rw [h, map_smul, smul_eq_mul, mul_comm]
  have he : L.comp (ContinuousLinearMap.pi f) = ∑ i, c i • f i := by
    ext x
    rw [ContinuousLinearMap.comp_apply, expL, sum_apply]
    rfl
  rw [he,map_sum,expL]
  simp only [map_smul, smul_eq_mul]

lemma finite_approx (z : D (D E)) (f : ℕ → D E) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : E, ‖x‖ ≤ ‖z‖ ∧ ∀ i < N, |f i x - z (f i)| < δ := by
  let F : Fin N → D E := fun i => f i
  let T := ContinuousLinearMap.pi F
  let S := T '' Metric.closedBall (0 : E) ‖z‖
  let b : Fin N → ℝ := fun i => z (F i)
  have hc : Convex ℝ S := (convex_closedBall (0 : E) ‖z‖).linear_image T.toLinearMap
  have hb : b ∈ closure S := by
    by_contra ht
    obtain ⟨L,u,hl,hb⟩ := geometric_hahn_banach_closed_point hc.closure isClosed_closure ht
    have hu : 0 < u := by
      have h := hl (T 0) (subset_closure ⟨0, by simp, rfl⟩)
      simpa using h
    let l := L.comp T
    have hz : u < z l := by
      dsimp [l,T]
      rw [finite_coordinate]
      exact hb
    have hp : u < ‖z‖ * ‖l‖ :=
      hz.trans_le (le_abs_self _ |>.trans (abs_apply _ _))
    have hr : 0 < ‖z‖ := pos_of_mul_pos_left (hu.trans hp) (norm_nonneg l)
    obtain ⟨x,hx,hxl⟩ := pos_test l ((div_lt_iff₀ hr).2 (by rwa [mul_comm]))
    have hh := hl (T (‖z‖ • x)) (subset_closure ⟨‖z‖ • x, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_norm]
      exact mul_le_of_le_one_right hr.le hx, rfl⟩)
    change l (‖z‖ • x) < u at hh
    rw [map_smul,smul_eq_mul,mul_comm] at hh
    exact hh.not_ge ((div_lt_iff₀ hr).mp hxl).le
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hb δ hδ
  rw [dist_comm,dist_eq_norm] at hd
  refine ⟨x, by simpa [Metric.mem_closedBall] using hx, fun i hi => ?_⟩
  have h := (norm_le_pi_norm (T x - b) (⟨i,hi⟩ : Fin N)).trans_lt hd
  exact h

end Diestel
