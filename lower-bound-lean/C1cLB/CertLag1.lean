module

public import C1cLB.FastOps
public import C1cLB.LagData1
public import C1cLB.LagData2

@[expose] public section

namespace C1cLB

theorem lag_vca_9_ok : checkLagCellVcaFast cellUL_9 cellUR_9 cellG_9 = true := by decide +kernel
theorem lag_step_9_ok : pEq cellG_10 (pAdd cellG_9 (deltaContribH cellD_9)) = true := by decide +kernel
theorem lag_vca_10_ok : checkLagCellVcaFast cellUL_10 cellUR_10 cellG_10 = true := by decide +kernel
theorem lag_step_10_ok : pEq cellG_11 (pAdd cellG_10 (deltaContribH cellD_10)) = true := by decide +kernel
theorem lag_vca_11_ok : checkLagCellVcaFast cellUL_11 cellUR_11 cellG_11 = true := by decide +kernel
theorem lag_step_11_ok : pEq cellG_12 (pAdd cellG_11 (deltaContribH cellD_11)) = true := by decide +kernel
theorem lag_vca_12_ok : checkLagCellVcaFast cellUL_12 cellUR_12 cellG_12 = true := by decide +kernel
theorem lag_step_12_ok : pEq cellG_13 (pAdd cellG_12 (deltaContribH cellD_12)) = true := by decide +kernel
theorem lag_vca_13_ok : checkLagCellVcaFast cellUL_13 cellUR_13 cellG_13 = true := by decide +kernel
theorem lag_step_13_ok : pEq cellG_14 (pAdd cellG_13 (deltaContribH cellD_13)) = true := by decide +kernel
theorem lag_vca_14_ok : checkLagCellVcaFast cellUL_14 cellUR_14 cellG_14 = true := by decide +kernel
theorem lag_step_14_ok : pEq cellG_15 (pAdd cellG_14 (deltaContribH cellD_14)) = true := by decide +kernel
theorem lag_vca_15_ok : checkLagCellVcaFast cellUL_15 cellUR_15 cellG_15 = true := by decide +kernel
theorem lag_step_15_ok : pEq cellG_16 (pAdd cellG_15 (deltaContribH cellD_15)) = true := by decide +kernel
theorem lag_vca_16_ok : checkLagCellVcaFast cellUL_16 cellUR_16 cellG_16 = true := by decide +kernel
theorem lag_step_16_ok : pEq cellG_17 (pAdd cellG_16 (deltaContribH cellD_16)) = true := by decide +kernel
theorem lag_vca_17_ok : checkLagCellVcaFast cellUL_17 cellUR_17 cellG_17 = true := by decide +kernel
theorem lag_step_17_ok : pEq cellG_18 (pAdd cellG_17 (deltaContribH cellD_17)) = true := by decide +kernel

end C1cLB
