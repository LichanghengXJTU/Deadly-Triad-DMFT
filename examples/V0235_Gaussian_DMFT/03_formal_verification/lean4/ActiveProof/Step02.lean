import DMFTFoundations

noncomputable section

namespace V0235Cert

open DMFTFoundations

def step02_c_w (B N : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def step02_c_pi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def step02_c_eta (B M : ℕ) (eta_f : ℝ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

def step02_kw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  Real.sqrt (B : ℝ) * step02_c_w B N eta_w

def step02_k_pi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  Real.sqrt (B : ℝ) * step02_c_pi B M eta_pi

def step02_k_eta (B M : ℕ) (eta_f : ℝ) : ℝ :=
  Real.sqrt (B : ℝ) * step02_c_eta B M eta_f

def step02_Fw (B N : ℕ) (eta_w rho fetaS Delta : ℝ) (phi_s : Vec) (j : ℕ) : ℝ :=
  eta_w * rho * fetaS * Delta * phi_s j /
    ((B : ℝ) * Real.sqrt (N : ℝ))

def step02_Fpi (B M : ℕ) (eta_pi sig_pi rho Delta R_act : ℝ) (psi_s : Vec) (j : ℕ) : ℝ :=
  eta_pi * rho * Delta * R_act * psi_s j /
    ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)

def step02_Feta (B M : ℕ) (eta_f iNext gamma rho fetaS fetaP : ℝ)
    (psi_next : Vec) (j : ℕ) : ℝ :=
  eta_f * (iNext + gamma * rho * fetaS - fetaP) * psi_next j /
    ((B : ℝ) * Real.sqrt (M : ℝ))

def step02_tau_target (M : ℕ) (b_mu b_pi : ℝ) (theta_mu theta_pi : Vec)
    (psi_s : Vec) : ℝ :=
  b_mu - b_pi +
    (Real.sqrt (M : ℝ))⁻¹ * dot M (fun j => theta_mu j - theta_pi j) psi_s

def step02_tau_constraint (M : ℕ) (b_mu b_pi : ℝ) (theta_mu theta_pi : Vec)
    (psi_s : Vec) (tau : ℝ) : ℝ :=
  tau - b_mu + b_pi -
    (Real.sqrt (M : ℝ))⁻¹ * dot M (fun j => theta_mu j - theta_pi j) psi_s

theorem v0235_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi : ℝ) (hsigpi : 0 < sig_pi)
    (eta_w eta_pi eta_f : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_mu theta_pi : Vec)
    (s s_next s2 j : ℕ)
    (rho fetaS Delta R_act iNext fetaP b_mu b_pi : ℝ)
    (H : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval s (fun x => dirac_eval s_next
      (fun y => dirac_eval s2 (fun z => H x y z))) = H s s_next s2) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (step02_tau_constraint M b_mu b_pi theta_mu theta_pi (psi s)
      (step02_tau_target M b_mu b_pi theta_mu theta_pi (psi s)) = 0) ∧
    (step02_Fw B N eta_w rho fetaS Delta (phi s) j =
      eta_w * rho * fetaS * Delta * (phi s j) /
        ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (step02_Fpi B M eta_pi sig_pi rho Delta R_act (psi s) j =
      eta_pi * rho * Delta * R_act * (psi s j) /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (step02_Feta B M eta_f iNext gamma rho fetaS fetaP (psi s_next) j =
      eta_f * (iNext + gamma * rho * fetaS - fetaP) * (psi s_next j) /
        ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (((step02_kw B N eta_w) / Real.sqrt (B : ℝ)) * rho * fetaS * Delta * (phi s j) =
      step02_Fw B N eta_w rho fetaS Delta (phi s) j) ∧
    (((step02_k_pi B M eta_pi) / Real.sqrt (B : ℝ)) *
        force_pi sig_pi rho Delta R_act * (psi s j) =
      step02_Fpi B M eta_pi sig_pi rho Delta R_act (psi s) j) ∧
    (((step02_k_eta B M eta_f) / Real.sqrt (B : ℝ)) *
        (iNext + gamma * rho * fetaS - fetaP) * (psi s_next j) =
      step02_Feta B M eta_f iNext gamma rho fetaS fetaP (psi s_next) j) := by
  have hBreal : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrtBpos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hBreal
  have hsqrtNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNreal
  have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMreal
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBreal
  have hsqrtBne : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt hsqrtBpos
  have hsqrtNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsqrtNpos
  have hsqrtMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsqrtMpos
  have hBNden : ((B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 :=
    mul_ne_zero hBne hsqrtNne
  have hBMden : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 :=
    mul_ne_zero hBne hsqrtMne
  have hsigpine : sig_pi ≠ 0 := ne_of_gt hsigpi
  have hsigpi2ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpine
  have hBM_sig_den : ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) ≠ 0 :=
    mul_ne_zero hBMden hsigpi2ne
  have h_dirac : dirac_eval s (fun x => dirac_eval s_next
      (fun y => dirac_eval s2 (fun z => H x y z))) = H s s_next s2 := by
    calc
      dirac_eval s (fun x => dirac_eval s_next
        (fun y => dirac_eval s2 (fun z => H x y z)))
          = dirac_eval s2 (fun z => H s s_next z) := by
            exact eq06_dirac_embedding_elimination s (fun _ : ℕ => s_next)
              (fun x y => dirac_eval s2 (fun z => H x y z))
      _ = H s s_next s2 := by rfl
  have h_td : proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have h_tau : step02_tau_constraint M b_mu b_pi theta_mu theta_pi (psi s)
      (step02_tau_target M b_mu b_pi theta_mu theta_pi (psi s)) = 0 := by
    unfold step02_tau_constraint step02_tau_target
    ring
  have h_Fw : step02_Fw B N eta_w rho fetaS Delta (phi s) j =
      eta_w * rho * fetaS * Delta * (phi s j) /
        ((B : ℝ) * Real.sqrt (N : ℝ)) := rfl
  have h_Fpi : step02_Fpi B M eta_pi sig_pi rho Delta R_act (psi s) j =
      eta_pi * rho * Delta * R_act * (psi s j) /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := rfl
  have h_Feta : step02_Feta B M eta_f iNext gamma rho fetaS fetaP (psi s_next) j =
      eta_f * (iNext + gamma * rho * fetaS - fetaP) * (psi s_next j) /
        ((B : ℝ) * Real.sqrt (M : ℝ)) := rfl
  have h_kw : ((step02_kw B N eta_w) / Real.sqrt (B : ℝ)) * rho * fetaS * Delta * (phi s j) =
      step02_Fw B N eta_w rho fetaS Delta (phi s) j := by
    unfold step02_kw step02_c_w step02_Fw
    field_simp [hsqrtBne, hBNden]
    ring
  have h_kpi : ((step02_k_pi B M eta_pi) / Real.sqrt (B : ℝ)) *
        force_pi sig_pi rho Delta R_act * (psi s j) =
      step02_Fpi B M eta_pi sig_pi rho Delta R_act (psi s) j := by
    unfold step02_k_pi step02_c_pi step02_Fpi force_pi
    field_simp [hsqrtBne, hBMden, hsigpi2ne, hBM_sig_den]
    ring
  have h_keta : ((step02_k_eta B M eta_f) / Real.sqrt (B : ℝ)) *
        (iNext + gamma * rho * fetaS - fetaP) * (psi s_next j) =
      step02_Feta B M eta_f iNext gamma rho fetaS fetaP (psi s_next) j := by
    unfold step02_k_eta step02_c_eta step02_Feta
    field_simp [hsqrtBne, hBMden]
    ring
  exact ⟨h_dirac, h_td, h_tau, h_Fw, h_Fpi, h_Feta, h_kw, h_kpi, h_keta⟩

end V0235Cert
