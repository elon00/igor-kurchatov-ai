import LeanVerify.Invariants
namespace LeanVerify
theorem igor_kurchatov_ai_curve_price_nonzero (supply : Nat) :
    igor_kurchatov_aiCurvePrice supply > 0 := by
  unfold igor_kurchatov_aiCurvePrice igor_kurchatov_aiInitialPrice
  omega

theorem igor_kurchatov_ai_unauthorized_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hAuth : caller != st.authority) : igor_kurchatov_aiDisburse st caller amt = none := by
  simp [igor_kurchatov_aiDisburse, hAuth]

theorem igor_kurchatov_ai_over_reserve_disburse_rejected (st : ReserveState) (caller amt : Nat)
    (hOver : amt > st.reserveLamports) : igor_kurchatov_aiDisburse st caller amt = none := by
  unfold igor_kurchatov_aiDisburse
  have hCmp : decide (amt > st.reserveLamports) = true := decide_eq_true hOver
  rw [hCmp]
  simp
end LeanVerify
