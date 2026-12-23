import DMFTFoundations

noncomputable section

namespace V0146Cert

open DMFTFoundations

def step02_dirac4 {Y1 Y2 Y3 Y4 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y3) (t4 : Y4)
    (G : Y1 → Y2 → Y3 → Y4 → ℝ) : ℝ :=
  dirac_eval t1
    (fun y1 : Y1 =>
      dirac_eval (t2 y1)
        (fun y2 : Y2 =>
          dirac_eval t3
            (fun y3 : Y3 =>
              dirac_eval t4
                (fun y4 : Y4 => G y1 y2 y3 y4))))

theorem v0146_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 Y4 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y3) (t4 : Y4)
    (G : Y1 → Y2 → Y3 → Y4 → ℝ)
    (N M B : ℕ)
    (gamma sig_pi rho Delta R_act i_src f_eta_next : ℝ)
    (k_c k_a : ℝ)
    (phi psi : ℕ → Vec) (u w w_R : Vec) (s s_next : ℕ)
    (c_w c_pi c_eta kw eta_pi eta_f : ℝ)
    (hcw : c_w = kw / Real.sqrt (B : ℝ))
    (hcpi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (hceta : c_eta = eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) :
    step02_dirac4 t1 t2 t3 t4 G = G t1 (t2 t1) t3 t4 ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2) ∧
    (dot N
        (fun j =>
          (c_w * k_c * rho * Delta) * phi s j
          + (c_pi * k_a * force_pi sig_pi rho Delta R_act) * psi s j
          + (c_eta * (i_src + gamma * rho * k_c - f_eta_next)) * psi s_next j)
        u
      = ((kw / Real.sqrt (B : ℝ)) * k_c * rho * Delta) * dot N (phi s) u
        + ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * k_a *
            force_pi sig_pi rho Delta R_act) * dot N (psi s) u
        + ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            (i_src + gamma * rho * k_c - f_eta_next)) * dot N (psi s_next) u)
    := by
  constructor
  · unfold step02_dirac4
    exact (eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 => dirac_eval t3
          (fun y3 => dirac_eval t4 (fun y4 => G y1 y2 y3 y4)))).trans
      (eq06_dirac_embedding_elimination t3 (fun _ : Y3 => t4)
        (fun y3 y4 => G t1 (t2 t1) y3 y4))
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · rfl
      · simpa only [dot_add_l, dot_scale_l, hcw, hcpi, hceta]

end V0146Cert
