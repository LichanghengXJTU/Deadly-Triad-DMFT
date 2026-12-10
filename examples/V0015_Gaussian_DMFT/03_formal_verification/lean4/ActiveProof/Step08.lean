import DMFTFoundations

noncomputable section

namespace V0015Cert

open DMFTFoundations

structure Param4 where
  p_w : Vec
  p_pi : Vec
  p_mu : Vec
  p_eta : Vec

def dot4 (N M : ℕ) (X Y : Param4) : ℝ :=
  dot N X.p_w Y.p_w + dot M X.p_pi Y.p_pi + dot M X.p_mu Y.p_mu +
    dot M X.p_eta Y.p_eta

theorem v0015_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param4) :
    (let detH := Hdd * Htt - Hdt ^ 2;
     let aD := (Htt * uD - Hdt * utau) / detH;
     let atau := (-Hdt * uD + Hdd * utau) / detH;
     -(1 / 2) * (uD * aD + utau * atau) =
       -(1 / (2 * detH)) *
         (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (dot4 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j,
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j,
          p_eta := fun j => Xnext.p_eta j - Xn.p_eta j }
      - dot4 N M Xhat Drift - dot4 N M Xhat xi_step =
      dot4 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j =>
            Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j =>
            Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j),
          p_eta := fun j =>
            Xnext.p_eta j - (Xn.p_eta j + Drift.p_eta j + xi_step.p_eta j) }) := by
  constructor
  · dsimp only
    have hdet2 : (2 : ℝ) * (Hdd * Htt - Hdt ^ 2) ≠ 0 := by
      intro h
      exact hdet (by linarith [h])
    field_simp [hdet, hdet2]
    ring
  · have hdot_add_r : ∀ (K : ℕ) (f g h : Vec),
        dot K f (fun j => g j + h j) = dot K f g + dot K f h := by
      intro K f g h
      dsimp [dot]
      rw [← sumN_plus]
      apply sumN_ext
      intro j hj
      ring
    have hdot_sub_r : ∀ (K : ℕ) (f g h : Vec),
        dot K f (fun j => g j - h j) = dot K f g - dot K f h := by
      intro K f g h
      dsimp [dot]
      rw [← sumN_minus]
      apply sumN_ext
      intro j hj
      ring
    have hlin : ∀ (K : ℕ) (f g h p q : Vec),
        dot K f (fun j => g j - h j) - dot K f p - dot K f q =
          dot K f (fun j => g j - (h j + p j + q j)) := by
      intro K f g h p q
      calc
        dot K f (fun j => g j - h j) - dot K f p - dot K f q
            = dot K f (fun j => g j - h j) -
                (dot K f p + dot K f q) := by ring
        _ = dot K f (fun j => g j - h j) -
                dot K f (fun j => p j + q j) := by
              rw [← hdot_add_r K f p q]
        _ = dot K f (fun j => (g j - h j) - (p j + q j)) := by
              rw [hdot_sub_r K f (fun j => g j - h j)
                (fun j => p j + q j)]
        _ = dot K f (fun j => g j - (h j + p j + q j)) := by
              dsimp [dot]
              apply sumN_ext
              intro j hj
              ring
    have h_w := hlin N Xhat.p_w Xnext.p_w Xn.p_w Drift.p_w xi_step.p_w
    have h_pi := hlin M Xhat.p_pi Xnext.p_pi Xn.p_pi Drift.p_pi xi_step.p_pi
    have h_mu := hlin M Xhat.p_mu Xnext.p_mu Xn.p_mu Drift.p_mu xi_step.p_mu
    have h_eta := hlin M Xhat.p_eta Xnext.p_eta Xn.p_eta Drift.p_eta xi_step.p_eta
    dsimp [dot4]
    linarith [h_w, h_pi, h_mu, h_eta]

end V0015Cert
end
