import LeanVerify.Transitions
namespace LeanVerify
def igor_kurchatov_aiCurvePrice (supply : Nat) : Nat :=
  igor_kurchatov_aiInitialPrice + igor_kurchatov_aiSlope * supply
end LeanVerify
