import DMFTFoundations

noncomputable section

namespace V0013Cert

open DMFTFoundations

theorem v0013_step05_grouped_order_parameters
    (B N M : ℕ) (kc ka Gw Gpi eps_eta : ℝ)
    (jw jp jm je : ℝ)
    (Kww Kpp Kmm Kee Kwp Kwm Kwe Kpm Kpe Kme : ℝ) :
    ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)) ∧
    ((kc * Gw) ^ 2 + 2 * (kc * Gw) * (ka * Gpi) + (ka * Gpi) ^ 2
       + 2 * (kc * Gw) * eps_eta + 2 * (ka * Gpi) * eps_eta + eps_eta ^ 2
      =
      kc ^ 2 * Gw ^ 2 + 2 * (kc * ka) * (Gw * Gpi) + ka ^ 2 * Gpi ^ 2
       + 2 * (kc * eps_eta) * Gw + 2 * (ka * eps_eta) * Gpi + eps_eta ^ 2) ∧
    (-(1 / 2) * (Kww * jw ^ 2 + Kpp * jp ^ 2 + Kmm * jm ^ 2 + Kee * je ^ 2
       + 2 * Kwp * jw * jp + 2 * Kwm * jw * jm + 2 * Kwe * jw * je
       + 2 * Kpm * jp * jm + 2 * Kpe * jp * je + 2 * Kme * jm * je)
      =
      -(1 / 2) * (Kww * (jw * jw) + Kpp * (jp * jp) + Kmm * (jm * jm) + Kee * (je * je)
       + 2 * Kwp * (jw * jp) + 2 * Kwm * (jw * jm) + 2 * Kwe * (jw * je)
       + 2 * Kpm * (jp * jm) + 2 * Kpe * (jp * je) + 2 * Kme * (jm * je))) := by
  constructor
  · ring
  · constructor
    · ring
    · ring

end V0013Cert

end
