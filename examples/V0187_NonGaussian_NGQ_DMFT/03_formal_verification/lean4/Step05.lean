import DMFTFoundations

noncomputable section

namespace V0187Cert

open DMFTFoundations

def Step05_Qww (B : ℕ) (K : Mat) (kc c : Vec) : ℝ :=
  blin B B K (fun i => kc i * c i) (fun i => kc i * c i)

def Step05_Qwp (B : ℕ) (L : Mat) (kc ka c d : Vec) : ℝ :=
  blin B B L (fun i => kc i * c i) (fun j => ka j * d j)

def Step05_Qpp (B : ℕ) (K : Mat) (ka d : Vec) : ℝ :=
  blin B B K (fun i => ka i * d i) (fun j => ka j * d j)

def Step05_Qww_poly (B : ℕ) (K : Mat) (kc c : Vec) : ℝ :=
  sumN B (fun i => sumN B (fun j => (kc i * kc j) * (c i * c j) * K i j))

def Step05_Qwp_poly (B : ℕ) (L : Mat) (kc ka c d : Vec) : ℝ :=
  sumN B (fun i => sumN B (fun j => (kc i * ka j) * (c i * d j) * L i j))

def Step05_Qpp_poly (B : ℕ) (K : Mat) (ka d : Vec) : ℝ :=
  sumN B (fun i => sumN B (fun j => (ka i * ka j) * (d i * d j) * K i j))

theorem v0187_ngq_step05_trace_Q_parameters
    (B : ℕ) (K L : Mat) (kc ka c d : Vec) :
    (Step05_Qww B K kc c = Step05_Qww_poly B K kc c) ∧
    (Step05_Qwp B L kc ka c d = Step05_Qwp_poly B L kc ka c d) ∧
    (Step05_Qpp B K ka d = Step05_Qpp_poly B K ka d) ∧
    ((Step05_Qww B K kc c - Step05_Qww_poly B K kc c) +
      2 * (Step05_Qwp B L kc ka c d - Step05_Qwp_poly B L kc ka c d) +
      3 * (Step05_Qpp B K ka d - Step05_Qpp_poly B K ka d) = 0) := by
  have hww : Step05_Qww B K kc c = Step05_Qww_poly B K kc c := by
    unfold Step05_Qww Step05_Qww_poly blin
    apply sumN_ext
    intro i hi
    apply sumN_ext
    intro j hj
    dsimp only
    ring
  have hwp : Step05_Qwp B L kc ka c d = Step05_Qwp_poly B L kc ka c d := by
    unfold Step05_Qwp Step05_Qwp_poly blin
    apply sumN_ext
    intro i hi
    apply sumN_ext
    intro j hj
    dsimp only
    ring
  have hpp : Step05_Qpp B K ka d = Step05_Qpp_poly B K ka d := by
    unfold Step05_Qpp Step05_Qpp_poly blin
    apply sumN_ext
    intro i hi
    apply sumN_ext
    intro j hj
    dsimp only
    ring
  refine ⟨hww, hwp, hpp, ?_⟩
  rw [hww, hwp, hpp]
  ring

end V0187Cert
