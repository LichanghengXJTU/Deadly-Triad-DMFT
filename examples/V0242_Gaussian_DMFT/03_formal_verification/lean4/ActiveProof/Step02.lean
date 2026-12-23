import DMFTFoundations

noncomputable section

namespace V0242Cert

open DMFTFoundations

def step02_c_w (eta_w : ℝ) (B N : ℕ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def step02_c_pi (eta_pi : ℝ) (B M : ℕ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def step02_kw (sB eta_w : ℝ) (B N : ℕ) : ℝ :=
  sB * step02_c_w eta_w B N

def step02_force_w (rho Delta phis : ℝ) : ℝ :=
  rho * Delta * phis

def step02_force_pi_scaled (f_star sig_pi rho Delta R_act psis : ℝ) : ℝ :=
  f_star * force_pi sig_pi rho Delta R_act * psis

def step02_scale_rhs
    (eta_w eta_pi : ℝ) (B M N : ℕ) (sB : ℝ)
    (f_w f_pi : ℝ) : ℝ :=
  eta_w * f_w / (sB * Real.sqrt (N : ℝ)) +
    eta_pi * f_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

theorem v0242_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ) (sB eta_w eta_pi gamma sig_pi rho Delta R_act f_star : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (phis psis : ℝ)
    (hsB : sB ≠ 0) (hB : sB ^ 2 = (B : ℝ))
    (hN : 0 < N) (hM : 0 < M) (hsig_pi : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next))) ∧
    (step02_kw sB eta_w B N * step02_force_w rho Delta phis +
          step02_c_pi eta_pi B M *
            step02_force_pi_scaled f_star sig_pi rho Delta R_act psis =
        step02_scale_rhs eta_w eta_pi B M N sB
          (step02_force_w rho Delta phis)
          (step02_force_pi_scaled f_star sig_pi rho Delta R_act psis)) ∧
    (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 =
        rho * Delta * R_act) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hsqrtM : Real.sqrt (M : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hsB2 : sB ^ 2 ≠ 0 := by
    simpa [pow_two] using mul_ne_zero hsB hsB
  have hsig2 : sig_pi ^ 2 ≠ 0 := by
    simpa [pow_two] using mul_ne_zero hsig_pi hsig_pi
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · dsimp only [step02_kw, step02_c_w, step02_c_pi, step02_force_w,
      step02_force_pi_scaled, step02_scale_rhs]
    rw [← hB]
    field_simp [hsB, hsB2, hsqrtN, hsqrtM] <;> ring
  · unfold force_pi
    field_simp [hsig2] <;> ring

end V0242Cert
