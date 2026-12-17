module

public import Bidual.ComplexDual
public import Bidual.Quotient

@[expose] public section

/-!
Realise the complexification as a closed complex subspace of the continuous
real-linear maps X* → ℂ. Both coordinates must come from the original space.
-/
noncomputable section
open Filter Topology NormedSpace
namespace Diestel
namespace Grid

abbrev Ambient := D Grid →L[ℝ] ℂ

local instance ambientGroup : NormedAddCommGroup Ambient := inferInstance
local instance ambientSpace : NormedSpace ℂ Ambient := inferInstance

def takeRe : Ambient →L[ℝ] D (D Grid) := ContinuousLinearMap.compL ℝ (D Grid) ℂ ℝ Complex.reCLM

def takeIm : Ambient →L[ℝ] D (D Grid) := ContinuousLinearMap.compL ℝ (D Grid) ℂ ℝ Complex.imCLM

lemma takeRe_val (v : Ambient) (f : D Grid) : takeRe v f = (v f).re := rfl
lemma takeIm_val (v : Ambient) (f : D Grid) : takeIm v f = (v f).im := rfl

lemma takeRe_smul (c : ℂ) (v : Ambient) :
    takeRe (c • v) = c.re • takeRe v - c.im • takeIm v := by
  ext f
  simp only [takeRe_val,takeIm_val,smul_apply,sub_apply,smul_eq_mul,Complex.mul_re]

lemma takeIm_smul (c : ℂ) (v : Ambient) :
    takeIm (c • v) = c.re • takeIm v + c.im • takeRe v := by
  ext f
  simp only [takeRe_val,takeIm_val,smul_apply,add_apply,smul_eq_mul,Complex.mul_im]

def complexSub : Submodule ℂ Ambient where
  carrier := {v | takeRe v ∈ original ∧ takeIm v ∈ original}
  zero_mem' := by
    constructor <;> rw [map_zero] <;> exact original.zero_mem
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨by rw [map_add]; exact original.add_mem hu hv,
      by rw [map_add]; exact original.add_mem hu' hv'⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    constructor
    · rw [takeRe_smul]
      exact original.sub_mem (original.smul_mem _ hu) (original.smul_mem _ hu')
    · rw [takeIm_smul]
      exact original.add_mem (original.smul_mem _ hu') (original.smul_mem _ hu)

instance complex_closed : IsClosed (complexSub : Set Ambient) :=
  (original_closed.preimage takeRe.continuous).inter
    (original_closed.preimage takeIm.continuous)

abbrev ComplexGrid := ↥complexSub

lemma complete_complex : CompleteSpace ComplexGrid := by
  exact IsClosed.completeSpace_coe

def realRange : Grid ≃L[ℝ] ↥original :=
  (inclusionInDoubleDualLi ℝ (E := Grid)).equivRange.toContinuousLinearEquiv

lemma realRange_val (x : Grid) : (realRange x).val = canonical x := rfl

def forgetC : ComplexGrid →L[ℝ] Ambient := complexSub.subtypeL.restrictScalars ℝ

def coordRe : ComplexGrid →L[ℝ] Grid :=
  realRange.symm.toContinuousLinearMap.comp
    ((takeRe.comp forgetC).codRestrict original fun x => x.property.1)

def coordIm : ComplexGrid →L[ℝ] Grid :=
  realRange.symm.toContinuousLinearMap.comp
    ((takeIm.comp forgetC).codRestrict original fun x => x.property.2)

lemma re_coord (v : ComplexGrid) : canonical (coordRe v) = takeRe v.val := by
  rw [← realRange_val]
  change (realRange (realRange.symm ⟨takeRe v.val,v.property.1⟩)).val = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

lemma im_coord (v : ComplexGrid) : canonical (coordIm v) = takeIm v.val := by
  rw [← realRange_val]
  change (realRange (realRange.symm ⟨takeIm v.val,v.property.2⟩)).val = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

def intoAmbient : Grid →L[ℝ] Ambient :=
  (ContinuousLinearMap.compL ℝ (D Grid) ℝ ℂ Complex.ofRealCLM).comp canonical

lemma ambient_val (x : Grid) (f : D Grid) : intoAmbient x f = (f x : ℂ) := rfl

lemma ambient_re (x : Grid) : takeRe (intoAmbient x) = canonical x := by
  ext f
  rw [takeRe_val,ambient_val,Complex.ofReal_re]
  rfl

lemma ambient_im (x : Grid) : takeIm (intoAmbient x) = 0 := by
  ext f
  rw [takeIm_val,ambient_val,Complex.ofReal_im,zero_apply]

def realPart : Grid →L[ℝ] ComplexGrid :=
  intoAmbient.codRestrict (complexSub.restrictScalars ℝ) fun x =>
    ⟨by rw [ambient_re]; exact ⟨x,rfl⟩, by rw [ambient_im]; exact original.zero_mem⟩

def imagPart : Grid →L[ℝ] ComplexGrid := Complex.I • realPart

lemma coord_realPart (x : Grid) : coordRe (realPart x) = x := by
  apply (inclusionInDoubleDualLi ℝ (E := Grid)).injective
  change canonical (coordRe (realPart x)) = canonical x
  rw [re_coord]
  exact ambient_re x

lemma parts_sum (v : ComplexGrid) : realPart (coordRe v) + imagPart (coordIm v) = v := by
  apply Subtype.ext
  ext f
  change (canonical (coordRe v) f : ℂ) + Complex.I * (canonical (coordIm v) f : ℂ) = v.val f
  rw [re_coord,im_coord,takeRe_val,takeIm_val,mul_comm,Complex.re_add_im]

theorem complex_groth : CGroth ComplexGrid :=
  complex_of_real ComplexGrid (groth_two realPart imagPart coordRe coordIm parts_sum groth)

theorem complex_bidual_fails : ¬ CGroth (CD (CD ComplexGrid)) := by
  intro hc
  have hr := real_of_complex _ hc
  let e := extendBidual ComplexGrid
  have h : Groth (D (D ComplexGrid)) :=
    groth_retract e.toContinuousLinearMap e.symm.toContinuousLinearMap e.symm_apply_apply hr
  exact not_groth_bidual (groth_bidual_retract realPart coordRe coord_realPart h)

theorem _root_.diestel_problem_four_complex :
    let G (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
      ∀ (f : ℕ → (E →L[ℂ] ℂ)) (g : E →L[ℂ] ℂ),
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
          ∀ z : (E →L[ℂ] ℂ) →L[ℂ] ℂ, Tendsto (fun n => z (f n)) atTop (𝓝 (z g))
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      G X → G ((X →L[ℂ] ℂ) →L[ℂ] ℂ) := by
  intro G h
  let _ := complete_complex
  exact complex_bidual_fails (h ComplexGrid complex_groth)

end Grid
end Diestel
