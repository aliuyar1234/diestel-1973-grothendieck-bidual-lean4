module

public import Bidual.Quotient
public import Bidual.Shrinking
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
List all finite subsets of ℕ, and let the nth functional on ℓ¹ sum positions
whose set contains n. Pointwise the sequence is null. Any proposed subsequence
can be made to alternate by taking a limit of point evaluations.
-/
noncomputable section
open Filter Topology
namespace Diestel
namespace Grid

def label (i : ℕ) : Finset ℕ := (Encodable.decode (α := Finset ℕ) i).getD ∅

lemma label_encode (s : Finset ℕ) : label (Encodable.encode s) = s := by
  simp [label,Encodable.encodek]

def bit (n i : ℕ) : ℝ := if n ∈ label i then 1 else 0

lemma bit_bound (n : ℕ) (x : SeqOne) (i : ℕ) : ‖bit n i * x i‖ ≤ ‖x i‖ := by
  unfold bit
  split <;> simp

lemma bit_summable (n : ℕ) (x : SeqOne) : Summable (fun i => bit n i * x i) :=
  .of_norm_bounded (seq_summable x) (bit_bound n x)

def bitTest (n : ℕ) : D SeqOne :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, bit n i * x i
      map_add' := fun x y => by
        simp only [lp.coeFn_add,Pi.add_apply,mul_add]
        exact (bit_summable n x).tsum_add (bit_summable n y)
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_left_comm (bit n _) c]
        exact (bit_summable n x).tsum_mul_left c }
    1 fun x => by
      have h := (bit_summable n x).hasSum.norm_le_of_bounded
        (seq_summable x).hasSum (bit_bound n x)
      rw [one_mul]
      exact h.trans_eq (by
        rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal) x]
        simp)

lemma bit_null (x : SeqOne) : Tendsto (fun n => bitTest n x) atTop (𝓝 0) := by
  have he (i : ℕ) : Tendsto (fun n => bit n i * x i) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(label i).eventually_cofinite_notMem.filter_mono
      (atTop_le_cofinite (α := ℕ))] with n hn
    simp [bit,hn]
  have h := tendsto_tsum_of_dominated_convergence (f := fun n i => bit n i * x i)
    (g := fun _ => 0) (seq_summable x) he (Eventually.of_forall fun n => bit_bound n x)
  rw [tsum_zero] at h
  exact h

def unitAt (i : ℕ) : SeqOne := lp.single 1 i 1

lemma unitAt_norm (i : ℕ) : ‖unitAt i‖ = 1 := by
  rw [unitAt,lp.norm_single zero_lt_one,norm_one]

lemma bit_unit (n i : ℕ) : bitTest n (unitAt i) = bit n i := by
  change (∑' j, bit n j * unitAt i j) = bit n i
  rw [tsum_eq_single i]
  · simp [unitAt]
  · intro j hj
    simp [unitAt,lp.single_apply,Pi.single_eq_of_ne hj]

def code (s : ℕ → ℕ) (m : ℕ) : ℕ :=
  Encodable.encode (((Finset.range m).filter fun n => n % 2 = 0).image s)

lemma code_bit {s : ℕ → ℕ} (hs : StrictMono s) {n m : ℕ} (h : n < m) :
    bit (s n) (code s m) = if n % 2 = 0 then 1 else 0 := by
  simp [bit,code,label_encode,Finset.mem_image,hs.injective.eq_iff,h]

lemma eval_unit_bound (i : ℕ) : ‖Free.evalAt (unitAt i)‖ ≤ 1 :=
  (Free.evalAt_le _).trans_eq (unitAt_norm i)

def alternate (s : ℕ → ℕ) : D (D SeqOne) :=
  U.weakLim (fun m => Free.evalAt (unitAt (code s m))) 1 (fun _ => eval_unit_bound _)

lemma alternate_val {s : ℕ → ℕ} (hs : StrictMono s) (n : ℕ) :
    alternate s (bitTest (s n)) = if n % 2 = 0 then 1 else 0 := by
  have ht := U.tendsto_weakLim (fun m => Free.evalAt (unitAt (code s m))) 1
    (fun _ => eval_unit_bound _) (bitTest (s n))
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [(eventually_gt_atTop n).filter_mono U.2] with m hm
  rw [Free.evalAt_val,bit_unit,code_bit hs hm]

lemma not_alternating_cauchy : ¬ CauchySeq (fun n : ℕ => if n % 2 = 0 then (1:ℝ) else 0) := by
  intro hc
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete hc
  have he : StrictMono (fun n : ℕ => 2*n) := by
    intro i j h
    dsimp only
    omega
  have ho : StrictMono (fun n : ℕ => 2*n+1) := by
    intro i j h
    dsimp only
    omega
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 r) := by
    simpa [Function.comp_def] using hr.comp he.tendsto_atTop
  have h0 : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 r) := by
    exact (hr.comp ho.tendsto_atTop).congr' (Eventually.of_forall fun n => by
      simp only [Function.comp_apply,ite_eq_right (by omega : ¬(2*n+1)%2 = 0)])
  exact zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds h0).trans
    (tendsto_nhds_unique h1 tendsto_const_nhds))

def quotientBit (n : ℕ) : D Residue := pull readQuotient (bitTest n)

lemma quotientBit_insert (n : ℕ) : pull insertQuotient (quotientBit n) = bitTest n := by
  ext x
  rw [pull_val,quotientBit,pull_val,quotient_retract]

theorem quotient_no_extraction :
    ¬ ∀ (f : ℕ → D Residue) (g : D Residue),
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ L : D (D Residue), CauchySeq (fun n => L (f (s n))) := by
  intro h
  obtain ⟨s,hs,hc⟩ := h quotientBit 0 (fun x => bit_null (readQuotient x))
  have ht := hc ((alternate s).comp (pull insertQuotient))
  simp only [ContinuousLinearMap.comp_apply,quotientBit_insert,alternate_val hs] at ht
  exact not_alternating_cauchy ht

end Grid
end Diestel
