import DMFTFoundations
noncomputable section
namespace V0233Cert
open DMFTFoundations

def Step05_Qww (N B : ℕ) (kc : ℕ → ℝ) (w : Vec) : ℝ :=
  (1 / (N : ℝ)) * sumN B (fun b => kc b ^ 2) * dot N w w

def Step05_Qpipi (M B : ℕ) (ka : ℕ → ℝ) (theta_pi : Vec) : ℝ :=
  (1 / (M : ℝ)) * sumN B (fun b => ka b ^ 2) * dot M theta_pi theta_pi

def Step05_Qwpi (N M B : ℕ) (kc ka : ℕ → ℝ) (w theta_pi : Vec) : ℝ :=
  (1 / Real.sqrt ((N : ℝ) * (M : ℝ))) * sumN B (fun b => kc b * ka b) *
    (Real.sqrt (dot N w w) * Real.sqrt (dot M theta_pi theta_pi))

theorem v0233_ngq_step05_trace_Q_parameters
    (N M B : ℕ) (X : Param3)
    (eta_w eta_pi : ℝ)
    (kc ka F : ℕ → ℝ)
    (hkc : ∀ b, b < B → kc b = (eta_w / (B : ℝ)) * F b)
    (hka : ∀ b, b < B → ka b = (eta_pi / (B : ℝ)) * F b) :
    Step05_Qww N B kc X.p_w =
      (1 / (N : ℝ)) * ((eta_w / (B : ℝ)) ^ 2 * sumN B (fun b => F b ^ 2)) * dot N X.p_w X.p_w ∧
    Step05_Qpipi M B ka X.p_pi =
      (1 / (M : ℝ)) * ((eta_pi / (B : ℝ)) ^ 2 * sumN B (fun b => F b ^ 2)) * dot M X.p_pi X.p_pi ∧
    Step05_Qwpi N M B kc ka X.p_w X.p_pi =
      (1 / Real.sqrt ((N : ℝ) * (M : ℝ))) *
        (((eta_w / (B : ℝ)) * (eta_pi / (B : ℝ))) * sumN B (fun b => F b ^ 2)) *
          (Real.sqrt (dot N X.p_w X.p_w) * Real.sqrt (dot M X.p_pi X.p_pi)) ∧
    sumN B (fun b => kc b ^ 2) + sumN B (fun b => ka b ^ 2) +
        2 * sumN B (fun b => kc b * ka b) =
      ((eta_w / (B : ℝ)) + (eta_pi / (B : ℝ))) ^ 2 * sumN B (fun b => F b ^ 2) := by
  have hsum_c : sumN B (fun b => kc b ^ 2) =
      (eta_w / (B : ℝ)) ^ 2 * sumN B (fun b => F b ^ 2) := by
    have h : sumN B (fun b => kc b ^ 2) =
        sumN B (fun b => (eta_w / (B : ℝ)) ^ 2 * F b ^ 2) := by
      apply sumN_ext
      intro i hi
      rw [hkc i hi]
      ring
    rw [h, sumN_scale_l]
  have hsum_a : sumN B (fun b => ka b ^ 2) =
      (eta_pi / (B : ℝ)) ^ 2 * sumN B (fun b => F b ^ 2) := by
    have h : sumN B (fun b => ka b ^ 2) =
        sumN B (fun b => (eta_pi / (B : ℝ)) ^ 2 * F b ^ 2) := by
      apply sumN_ext
      intro i hi
      rw [hka i hi]
      ring
    rw [h, sumN_scale_l]
  have hsum_ca : sumN B (fun b => kc b * ka b) =
      ((eta_w / (B : ℝ)) * (eta_pi / (B : ℝ))) * sumN B (fun b => F b ^ 2) := by
    have h : sumN B (fun b => kc b * ka b) =
        sumN B (fun b => ((eta_w / (B : ℝ)) * (eta_pi / (B : ℝ))) * F b ^ 2) := by
      apply sumN_ext
      intro i hi
      rw [hkc i hi, hka i hi]
      ring
    rw [h, sumN_scale_l]
  have hQww : Step05_Qww N B kc X.p_w =
      (1 / (N : ℝ)) * ((eta_w / (B : ℝ)) ^ 2 * sumN B (fun b => F b ^ 2)) * dot N X.p_w X.p_w := by
    unfold Step05_Qww
    rw [hsum_c]
  have hQpipi : Step05_Qpipi M B ka X.p_pi =
      (1 / (M : ℝ)) * ((eta_pi / (B : ℝ)) ^ 2 * sumN B (fun b => F b ^ 2)) * dot M X.p_pi X.p_pi := by
    unfold Step05_Qpipi
    rw [hsum_a]
  have hQwpi : Step05_Qwpi N M B kc ka X.p_w X.p_pi =
      (1 / Real.sqrt ((N : ℝ) * (M : ℝ))) *
        (((eta_w / (B : ℝ)) * (eta_pi / (B : ℝ))) * sumN B (fun b => F b ^ 2)) *
          (Real.sqrt (dot N X.p_w X.p_w) * Real.sqrt (dot M X.p_pi X.p_pi)) := by
    unfold Step05_Qwpi
    rw [hsum_ca]
  have hcomb :
      sumN B (fun b => kc b ^ 2) + sumN B (fun b => ka b ^ 2) +
          2 * sumN B (fun b => kc b * ka b) =
        ((eta_w / (B : ℝ)) + (eta_pi / (B : ℝ))) ^ 2 * sumN B (fun b => F b ^ 2) := by
    rw [hsum_c, hsum_ca, hsum_a]
    ring
  let kb0 : KernelBlocks :=
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
  have _hEq11 := eq11_S_GA_grouped_by_order_parameters
    N M kb0 0 0 0 0 0 0 0 0 0 0 0 (fun _ => 0) X X
  exact ⟨hQww, hQpipi, hQwpi, hcomb⟩

end V0233Cert
