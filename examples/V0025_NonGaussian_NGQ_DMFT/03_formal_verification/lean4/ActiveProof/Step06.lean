import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step06_weighted_macro_split
    (gw1 gw2 gp1 gp2 lp1 lp2 lw lpi lmu lr1 lr2
      wcur wnext thpicur thpin thmucur thmun
      r1 r2 mmu1 mpi1 sigmu xi1 mmu2 mpi2 xi2 : ℝ) :
    ((2 : ℝ) / 2 *
        (((gw1 ^ 2 + gw2 ^ 2) / (2 : ℝ)) +
          ((gp1 ^ 2 + gp2 ^ 2) / (2 : ℝ))) +
      (2 : ℝ) * ((gw1 * gp1 + gw2 * gp2) / (2 : ℝ)) +
      (lw * (wnext - wcur) + lpi * (thpin - thpicur) +
        lmu * (thmun - thmucur)) +
      lr1 * (r1 - mmu1 + mpi1 - sigmu * xi1) +
      lr2 * (r2 - mmu2 + mpi2 - sigmu * xi2) +
      (-lp1 - (1 / (2 : ℝ)) *
          (lw * (wnext - wcur) + lpi * (thpin - thpicur) +
            lmu * (thmun - thmucur)) -
        lr1 * (r1 - mmu1 + mpi1 - sigmu * xi1)) +
      (-lp2 - (1 / (2 : ℝ)) *
          (lw * (wnext - wcur) + lpi * (thpin - thpicur) +
            lmu * (thmun - thmucur)) -
        lr2 * (r2 - mmu2 + mpi2 - sigmu * xi2))) =
      ((1 / (2 : ℝ)) * (gw1 + gp1) ^ 2 +
        (1 / (2 : ℝ)) * (gw2 + gp2) ^ 2 - lp1 - lp2) := by
  ring

end V0025Cert
