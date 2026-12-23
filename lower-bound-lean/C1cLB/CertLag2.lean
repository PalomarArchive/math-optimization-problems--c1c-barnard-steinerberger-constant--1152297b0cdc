module

public import C1cLB.FastOps
public import C1cLB.LagData2
public import C1cLB.LagData3

@[expose] public section

namespace C1cLB

theorem lag_vca_18_ok : checkLagCellVcaFast cellUL_18 cellUR_18 cellG_18 = true := by decide +kernel
theorem lag_step_18_ok : pEq cellG_19 (pAdd cellG_18 (deltaContribH cellD_18)) = true := by decide +kernel
theorem lag_vca_19_ok : checkLagCellVcaFast cellUL_19 cellUR_19 cellG_19 = true := by decide +kernel
theorem lag_step_19_ok : pEq cellG_20 (pAdd cellG_19 (deltaContribH cellD_19)) = true := by decide +kernel
theorem lag_vca_20_ok : checkLagCellVcaFast cellUL_20 cellUR_20 cellG_20 = true := by decide +kernel
theorem lag_step_20_ok : pEq cellG_21 (pAdd cellG_20 (deltaContribH cellD_20)) = true := by decide +kernel
theorem lag_vca_21_ok : checkLagCellVcaFast cellUL_21 cellUR_21 cellG_21 = true := by decide +kernel
theorem lag_step_21_ok : pEq cellG_22 (pAdd cellG_21 (deltaContribH cellD_21)) = true := by decide +kernel
theorem lag_vca_22_ok : checkLagCellVcaFast cellUL_22 cellUR_22 cellG_22 = true := by decide +kernel
theorem lag_step_22_ok : pEq cellG_23 (pAdd cellG_22 (deltaContribH cellD_22)) = true := by decide +kernel
theorem lag_vca_23_ok : checkLagCellVcaFast cellUL_23 cellUR_23 cellG_23 = true := by decide +kernel
theorem lag_step_23_ok : pEq cellG_24 (pAdd cellG_23 (deltaContribH cellD_23)) = true := by decide +kernel
theorem lag_vca_24_ok : checkLagCellVcaFast cellUL_24 cellUR_24 cellG_24 = true := by decide +kernel
theorem lag_step_24_ok : pEq cellG_25 (pAdd cellG_24 (deltaContribH cellD_24)) = true := by decide +kernel
theorem lag_vca_25_ok : checkLagCellVcaFast cellUL_25 cellUR_25 cellG_25 = true := by decide +kernel
theorem lag_step_25_ok : pEq cellG_26 (pAdd cellG_25 (deltaContribH cellD_25)) = true := by decide +kernel
theorem lag_vca_26_ok : checkLagCellVcaFast cellUL_26 cellUR_26 cellG_26 = true := by decide +kernel
theorem lag_step_26_ok : pEq cellG_27 (pAdd cellG_26 (deltaContribH cellD_26)) = true := by decide +kernel

end C1cLB
