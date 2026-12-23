import DMFTFoundations

noncomputable section

namespace V0190Cert

open DMFTFoundations

theorem v0190_ngq_step05_trace_Q_parameters
    (B : ℕ) (F k0 uw upi : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (eta_w eta_pi : ℝ) :
    sumN B (fun i => sumN B (fun j =>
      eta_w ^ 2 * (F i * uw i) * (F j * uw j) * K i j
      + eta_w * eta_pi * (F i * uw i) * (k0 j * upi j) * K i j
      + eta_pi * eta_w * (k0 i * upi i) * (F j * uw j) * K i j
      + eta_pi ^ 2 * (k0 i * upi i) * (k0 j * upi j) * K i j))
    = blin B B K
        (fun b => eta_w * (F b * uw b) + eta_pi * (k0 b * upi b))
        (fun b => eta_w * (F b * uw b) + eta_pi * (k0 b * upi b)) := by
  unfold blin
  apply sumN_ext
  intro i hi
  apply sumN_ext
  intro j hj
  ring

end V0190Cert

end
