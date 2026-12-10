import DMFTFoundations

noncomputable section

namespace V0022Cert

open DMFTFoundations

/-- Step 5 (V0022): regrouping of the multi-sector collective DMFT kernel
quadratic form in the collective currents `J1 = x_D * A + F_w`,
`J2 = -(gamma * x_D * A)`, `J3 = x_T * G + F_p` into the `H` second-moment
blocks (`D,D`), (`D,t`), (`t,t`), the linear `U` couplings and the constant `Q`
blocks, together with the quadratic multiplier scaling of those `Q` blocks
under `F_w -> k_c * G_w` and `F_p -> k_a * G_pi`. -/
theorem v0022_step05_grouped_order_parameters
    (K11 K12 K13 K22 K23 K33 A G Fw Fp xD xT gamm kc ka Gw Gpi Qww0 Qwp0 Qpp0 : ℝ) :
    (((-(1 / 2)) *
        (K11 * (xD * A + Fw) ^ 2
          + 2 * K12 * (xD * A + Fw) * (-(gamm * xD * A))
          + 2 * K13 * (xD * A + Fw) * (xT * G + Fp)
          + K22 * (-(gamm * xD * A)) ^ 2
          + 2 * K23 * (-(gamm * xD * A)) * (xT * G + Fp)
          + K33 * (xT * G + Fp) ^ 2))
      = ((-(1 / 2)) *
        ((A ^ 2 * (K11 - 2 * gamm * K12 + gamm ^ 2 * K22)) * xD ^ 2
          + 2 * (A * G * (K13 - gamm * K23)) * xD * xT
          + (K33 * G ^ 2) * xT ^ 2
          + 2 * (A * Fw * (K11 - gamm * K12)) * xD
          + 2 * (G * Fw * K13) * xT
          + 2 * (A * Fp * (K13 - gamm * K23)) * xD
          + 2 * (G * Fp * K33) * xT
          + K11 * Fw ^ 2
          + 2 * (K13 * Fw * Fp)
          + K33 * Fp ^ 2))) ∧
    (((kc * Gw) * (ka * Gpi)) = ((kc * ka) * (Gw * Gpi))) ∧
    ((Qww0 * (kc * Gw) ^ 2 + 2 * Qwp0 * (kc * Gw) * (ka * Gpi) + Qpp0 * (ka * Gpi) ^ 2)
      = (Qww0 * (kc ^ 2 * Gw ^ 2) + 2 * Qwp0 * (kc * ka * (Gw * Gpi)) + Qpp0 * (ka ^ 2 * Gpi ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

end V0022Cert
