module

public import Bidual.Projection

@[expose] public section

/-! A fixed column gives simultaneous bounded readings on the bidual.
Taking a common limit of the columns preserves every finite sum bound. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

def cell (i k : ℕ) : D Grid := (entry i k default).comp (row i)

lemma cell_val (i k : ℕ) (x : Grid) : cell i k x = entry i k default (x.data i) := rfl

lemma cell_le (i k : ℕ) : ‖cell i k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => ?_
  rw [Real.norm_eq_abs]
  exact (x.slot i k default).trans hx.le

def polarity (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

lemma polarity_abs (a : ℝ) : |polarity a| = 1 := by
  unfold polarity
  split <;> norm_num

lemma polarity_mul (a : ℝ) : polarity a * a = |a| := by
  unfold polarity
  split
  · next h => rw [one_mul, abs_of_nonneg h]
  · next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

lemma transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ → D E)
    (hp : ∀ (x : E) (s : Finset ℕ), (∑ i ∈ s, |p i x|) ≤ ‖x‖)
    (z : D (D E)) (s : Finset ℕ) : (∑ i ∈ s, |z (p i)|) ≤ ‖z‖ := by
  let c (i : ℕ) := polarity (z (p i))
  let L : D E := ∑ i ∈ s, c i • p i
  have hb : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => ?_
    dsimp only [L,c]
    rw [Real.norm_eq_abs, sum_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [smul_apply,smul_eq_mul,abs_mul,polarity_abs,one_mul]
    exact (hp x s).trans hx.le
  have he : z L = ∑ i ∈ s, |z (p i)| := by
    simp only [L,c,map_sum,map_smul,smul_eq_mul,polarity_mul]
  rw [← he]
  exact (le_abs_self _).trans ((abs_apply _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hb))

lemma column_transfer (z : D (D Grid)) (s : Finset ℕ) (k : ℕ) :
    (∑ i ∈ s, |z (cell i k)|) ≤ ‖z‖ :=
  transfer (fun i => cell i k) (fun x S => x.col_bound S k default) z s

abbrev U : Free := default

lemma cell_test_bound (i k : ℕ) : ‖Free.evalAt (cell i k)‖ ≤ 1 :=
  (Free.evalAt_le _).trans (cell_le i k)

def signal (i : ℕ) : D (D (D Grid)) :=
  U.weakLim (fun k => Free.evalAt (cell i k)) 1 (cell_test_bound i)

lemma read_signal (i : ℕ) (z : D (D Grid)) :
    Tendsto (fun k => z (cell i k)) U.filt (𝓝 (signal i z)) :=
  U.tendsto_weakLim _ _ (cell_test_bound i) z

lemma signal_bound (z : D (D Grid)) (s : Finset ℕ) :
    (∑ i ∈ s, |signal i z|) ≤ ‖z‖ := by
  have h := tendsto_finsetSum s (fun i _ => (read_signal i z).abs)
  exact le_of_tendsto h (Eventually.of_forall fun k => column_transfer z s k)

lemma signal_summable (z : D (D Grid)) : Summable (fun i => |signal i z|) :=
  summable_of_sum_le (fun _ => abs_nonneg _) (signal_bound z)

def prefixTest (n : ℕ) : D (D (D Grid)) := ∑ i ∈ Finset.range n, signal i

lemma prefix_le (n : ℕ) : ‖prefixTest n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro z hz
  rw [Real.norm_eq_abs, prefixTest, sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((signal_bound z _).trans hz.le)

def allTest : D (D (D Grid)) := U.weakLim prefixTest 1 prefix_le

lemma prefix_converges (z : D (D Grid)) :
    Tendsto (fun n => prefixTest n z) atTop (𝓝 (allTest z)) := by
  have ht : Tendsto (fun n => prefixTest n z) atTop (𝓝 (∑' i, signal i z)) := by
    simp only [prefixTest,sum_apply]
    exact (signal_summable z).of_abs.hasSum.tendsto_sum_nat
  have he := tendsto_nhds_unique (U.tendsto_weakLim prefixTest 1 prefix_le z) (ht.mono_left U.2)
  rw [show allTest z = _ from he]
  exact ht

end Grid
end Diestel
