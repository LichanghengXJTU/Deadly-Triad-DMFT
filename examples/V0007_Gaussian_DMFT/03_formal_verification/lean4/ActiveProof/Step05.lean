import DMFTFoundations
noncomputable section
namespace V0007Cert
open DMFTFoundations

theorem v0007_step05_grouped_order_parameters
  (cD1 cD2 cD3 cT1 cT2 cT3 cW1 cW2 cW3 cP1 cP2 cP3 cM1 cM2 cM3
    gD gT qw qp qm kc ka Gw Gpi : ℝ) :
  ((cD1 * gD + cT1 * gT + cW1 * qw + cP1 * qp + cM1 * qm) ^ 2
    + (cD2 * gD + cT2 * gT + cW2 * qw + cP2 * qp + cM2 * qm) ^ 2
    + (cD3 * gD + cT3 * gT + cW3 * qw + cP3 * qp + cM3 * qm) ^ 2
    = (cD1 ^ 2 + cD2 ^ 2 + cD3 ^ 2) * gD ^ 2
      + 2 * (cD1 * cT1 + cD2 * cT2 + cD3 * cT3) * gD * gT
      + (cT1 ^ 2 + cT2 ^ 2 + cT3 ^ 2) * gT ^ 2
      + 2 * ((cD1 * cW1 + cD2 * cW2 + cD3 * cW3) * gD * qw
           + (cT1 * cW1 + cT2 * cW2 + cT3 * cW3) * gT * qw
           + (cD1 * cP1 + cD2 * cP2 + cD3 * cP3) * gD * qp
           + (cT1 * cP1 + cT2 * cP2 + cT3 * cP3) * gT * qp
           + (cD1 * cM1 + cD2 * cM2 + cD3 * cM3) * gD * qm
           + (cT1 * cM1 + cT2 * cM2 + cT3 * cM3) * gT * qm)
      + (cW1 ^ 2 + cW2 ^ 2 + cW3 ^ 2) * qw ^ 2
      + 2 * ((cW1 * cP1 + cW2 * cP2 + cW3 * cP3) * qw * qp
           + (cW1 * cM1 + cW2 * cM2 + cW3 * cM3) * qw * qm
           + (cP1 * cM1 + cP2 * cM2 + cP3 * cM3) * qp * qm)
      + (cP1 ^ 2 + cP2 ^ 2 + cP3 ^ 2) * qp ^ 2
      + (cM1 ^ 2 + cM2 ^ 2 + cM3 ^ 2) * qm ^ 2)
  ∧ ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)) := by
  constructor <;> ring
end V0007Cert
