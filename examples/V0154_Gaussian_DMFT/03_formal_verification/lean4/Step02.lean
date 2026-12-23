import DMFTFoundations

noncomputable section

namespace V0154Cert

open DMFTFoundations

def Step02_cw (eta_w : ℝ) (B N : ℕ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (eta_pi : ℝ) (B M : ℕ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_kw (eta_w : ℝ) (B N : ℕ) : ℝ :=
  Real.sqrt (B : ℝ) * Step02_cw eta_w B N

def Step02_kpi (eta_pi : ℝ) (B M : ℕ) : ℝ :=
  Real.sqrt (B : ℝ) * Step02_cpi eta_pi B M

def Step02_Fw (k0 rho Delta phi_s : ℝ) : ℝ :=
  k0 * rho * Delta * phi_s

def Step02_Fpi (sig_pi rho Delta R_act psi_a : ℝ) : ℝ :=
  force_pi sig_pi rho Delta R_act * psi_a

theorem v0154_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B n : ℕ)
    (gamma eta_w eta_pi eta_mu b_mu sig_pi rho Delta R_act k0 phi_s psi_a : ℝ)
    (h_sig_pi : sig_pi ≠ 0)
    (P : Param3) (w_R : Vec) (phi : ℕ → Vec) (psi_s : Vec)
    (s s_next : ℕ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next -
          proj_V N phi P.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s) +
            gamma * dot N P.p_w (phi s_next))) ∧
    (((Real.sqrt (M : ℝ))⁻¹ * dot M P.p_mu psi_s +
            (1 - eta_mu) ^ n * b_mu) -
          ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p_pi psi_s) =
        (1 - eta_mu) ^ n * b_mu +
          (Real.sqrt (M : ℝ))⁻¹ *
            dot M (fun j => P.p_mu j - P.p_pi j) psi_s) ∧
    (Step02_Fpi sig_pi rho Delta R_act psi_a * sig_pi ^ 2 +
          Step02_cw eta_w B N * (B : ℝ) * Step02_Fw k0 rho Delta phi_s +
          Step02_cpi eta_pi B M * (B : ℝ) *
            Step02_Fpi sig_pi rho Delta R_act psi_a =
        rho * Delta * R_act * psi_a +
          Real.sqrt (B : ℝ) * Step02_kw eta_w B N *
            Step02_Fw k0 rho Delta phi_s +
          Real.sqrt (B : ℝ) * Step02_kpi eta_pi B M *
            Step02_Fpi sig_pi rho Delta R_act psi_a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · have hdot :
        dot M (fun j => P.p_mu j - P.p_pi j) psi_s =
          dot M P.p_mu psi_s - dot M P.p_pi psi_s :=
        dot_sub_l M P.p_mu P.p_pi psi_s
    rw [hdot]
    ring
  · have hs2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 h_sig_pi
    have hFpi_sig :
        Step02_Fpi sig_pi rho Delta R_act psi_a * sig_pi ^ 2 =
          rho * Delta * R_act * psi_a := by
      unfold Step02_Fpi force_pi
      field_simp [hs2] <;> ring
    have hBmul :
        Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg B)
    have hcwB :
        (B : ℝ) * Step02_cw eta_w B N =
          Real.sqrt (B : ℝ) * Step02_kw eta_w B N := by
      unfold Step02_kw
      calc
        (B : ℝ) * Step02_cw eta_w B N
            = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
                Step02_cw eta_w B N :=
              congrArg (fun x : ℝ => x * Step02_cw eta_w B N) hBmul.symm
        _ = Real.sqrt (B : ℝ) *
              (Real.sqrt (B : ℝ) * Step02_cw eta_w B N) := by ring
    have hpiB :
        (B : ℝ) * Step02_cpi eta_pi B M =
          Real.sqrt (B : ℝ) * Step02_kpi eta_pi B M := by
      unfold Step02_kpi
      calc
        (B : ℝ) * Step02_cpi eta_pi B M
            = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
                Step02_cpi eta_pi B M :=
              congrArg (fun x : ℝ => x * Step02_cpi eta_pi B M) hBmul.symm
        _ = Real.sqrt (B : ℝ) *
              (Real.sqrt (B : ℝ) * Step02_cpi eta_pi B M) := by ring
    calc
      Step02_Fpi sig_pi rho Delta R_act psi_a * sig_pi ^ 2 +
          Step02_cw eta_w B N * (B : ℝ) * Step02_Fw k0 rho Delta phi_s +
          Step02_cpi eta_pi B M * (B : ℝ) *
            Step02_Fpi sig_pi rho Delta R_act psi_a
          = rho * Delta * R_act * psi_a +
              ((B : ℝ) * Step02_cw eta_w B N) *
                Step02_Fw k0 rho Delta phi_s +
              ((B : ℝ) * Step02_cpi eta_pi B M) *
                Step02_Fpi sig_pi rho Delta R_act psi_a := by
            rw [hFpi_sig] <;> ring
      _ = rho * Delta * R_act * psi_a +
            (Real.sqrt (B : ℝ) * Step02_kw eta_w B N) *
              Step02_Fw k0 rho Delta phi_s +
            (Real.sqrt (B : ℝ) * Step02_kpi eta_pi B M) *
              Step02_Fpi sig_pi rho Delta R_act psi_a := by
            rw [hcwB, hpiB] <;> ring

end V0154Cert
