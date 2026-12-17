module

public import Bidual.FiniteTests
public import Bidual.Variation

@[expose] public section

/-!
For any positive functional one can find a single test vector whose nearby
vectors in the associated quadratic form pass arbitrarily many finite tests.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

def tube (f : ℕ → D Row) (z : D (D Row)) (δ : ℝ) (N : ℕ) : Set Row :=
  {x | ‖x‖ ≤ ‖z‖ ∧ ∀ i < N, |f i x - z (f i)| < δ}

lemma tube_mid {f : ℕ → D Row} {z : D (D Row)} {δ : ℝ} {N : ℕ}
    {x y : Row} (hx : x ∈ tube f z δ N) (hy : y ∈ tube f z δ N) :
    (1/2 : ℝ) • (x+y) ∈ tube f z δ N := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith [norm_add_le x y,hx.1,hy.1]
  · intro i hi
    rw [map_smul,map_add,smul_eq_mul]
    obtain ⟨hl,hu⟩ := abs_lt.mp (hx.2 i hi)
    obtain ⟨hl',hu'⟩ := abs_lt.mp (hy.2 i hi)
    rw [abs_lt]
    constructor <;> linarith

lemma energy_id (μ : D Row) (x y : Row) :
    μ ((y-x)*(y-x)) + 4 * μ (((1/2:ℝ) • (x+y)) * ((1/2:ℝ) • (x+y))) =
      2 * μ (x*x) + 2 * μ (y*y) := by
  have hh : (y-x)*(y-x) + (4:ℝ) • (((1/2:ℝ) • (x+y)) * ((1/2:ℝ) • (x+y))) =
      (2:ℝ) • (x*x) + (2:ℝ) • (y*y) := by
    apply lp.ext
    funext i
    simp only [add_val, sub_val, mul_val, smul_val]
    ring
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg (fun w => μ w) hh

lemma small_difference (f : ℕ → D Row) (z : D (D Row)) {μ : D Row} (hμ : Positive μ)
    {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) :
    ∃ x : Row, ‖x‖ ≤ ‖z‖ ∧ ∀ i : ℕ, ∃ y : Row, ‖y‖ ≤ ‖z‖ ∧
      |f i y - z (f i)| < δ ∧ μ ((y-x)*(y-x)) < e := by
  let S := tube f z δ
  let V (N : ℕ) := (fun x : Row => μ (x*x)) '' S N
  let a (N : ℕ) := sInf (V N)
  have vn (N : ℕ) : (V N).Nonempty :=
    Set.Nonempty.image _ (show (S N).Nonempty from finite_approx z f N hδ)
  have vb (N : ℕ) : BddBelow (V N) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact hμ.sq x
  have ha (N : ℕ) (x : Row) (hx : x ∈ S N) : a N ≤ μ (x*x) :=
    csInf_le (vb N) ⟨x,hx,rfl⟩
  have hu : BddAbove (Set.range a) := by
    refine ⟨‖μ‖ * (‖z‖ * ‖z‖), ?_⟩
    rintro _ ⟨N,rfl⟩
    obtain ⟨x,hx⟩ : (S N).Nonempty := finite_approx z f N hδ
    exact (ha N x hx).trans ((le_abs_self _).trans ((abs_apply μ _).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le x x).trans
        (mul_self_le_mul_self (norm_nonneg x) hx.1)) (norm_nonneg μ))))
  let r := sSup (Set.range a)
  have approx (N : ℕ) : ∃ x ∈ S N, μ (x*x) < r + e/16 := by
    have hu' : a N ≤ r := le_csSup hu (Set.mem_range_self N)
    obtain ⟨_,⟨x,hx,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (vn N)
      (show a N < r + e/16 by linarith)
    exact ⟨x,hx,hl⟩
  obtain ⟨_,⟨N,rfl⟩,hl⟩ := exists_lt_of_lt_csSup (Set.range_nonempty a)
    (show r - e/16 < r by linarith)
  obtain ⟨x,hx,hqx⟩ := approx N
  refine ⟨x,hx.1,fun i => ?_⟩
  obtain ⟨y,hy,hqy⟩ := approx (N+i+1)
  have hy' : y ∈ S N := ⟨hy.1, fun j hj => hy.2 j (by omega)⟩
  refine ⟨y,hy.1,hy.2 i (by omega),?_⟩
  have hm := ha N _ (tube_mid hx hy')
  linarith [energy_id μ x y]
end Row
end Diestel
