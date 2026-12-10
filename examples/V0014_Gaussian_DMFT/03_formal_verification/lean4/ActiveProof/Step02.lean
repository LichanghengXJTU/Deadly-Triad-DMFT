import DMFTFoundations

noncomputable section

namespace V0014Cert

open DMFTFoundations

theorem v0014_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma rho iS fS fSp psiSp Gw Gpi cw cpi ceta : ℝ)
    (phi : ℕ → Vec) (w wR : Vec) (s s_next : ℕ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (G : ℝ → ℝ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi wR s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => wR j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((iS + gamma * rho * fS - fSp) = (iS - fSp) + gamma * rho * fS) ∧
    (cw * Gw + cpi * Gpi + ceta * ((iS + gamma * rho * fS - fSp) * psiSp) =
      cw * Gw + cpi * Gpi + ceta * (((iS - fSp) + gamma * rho * fS) * psiSp)) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w wR s s_next
    · constructor
      · ring
      · ring

end V0014Cert

end
