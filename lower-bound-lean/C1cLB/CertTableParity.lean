module

public import C1cLB.FastOps
public import C1cLB.LagData0
public import C1cLB.LagData1
public import C1cLB.LagData2
public import C1cLB.LagData3
public import C1cLB.LagData4
public import C1cLB.LagData5

@[expose] public section

namespace C1cLB

theorem break_pts_data_eq : allBreakPtsData = allBreakPts := by decide +kernel
theorem lag_deltas_data_eq : allLagDeltasData = allLagDeltas := by decide +kernel
theorem conv_div_data_eq : convDivListData = convDivList := by decide +kernel
theorem jump_poly_table_eq : jumpPolyTableData = allBreakPtsData.map (fun pt => (pt, jumpPolyAt pt)) := by decide +kernel
theorem jump_deriv_table_eq : jumpDerivTableData = jumpPolyTableData.map (fun e => (e.1, mulFact e.2)) := by decide +kernel
theorem lag_u0_eq : cellUR_0 = xDen := by decide +kernel
theorem lag_g0_eq : pEq cellG_0 initGPolyH = true := by decide +kernel
def flatLagDs : List Int := [
  cellD_0, cellD_1, cellD_2, cellD_3, cellD_4, cellD_5, cellD_6, cellD_7, cellD_8, cellD_9, cellD_10, cellD_11, cellD_12, cellD_13, cellD_14, cellD_15, cellD_16, cellD_17, cellD_18, cellD_19, cellD_20, cellD_21, cellD_22, cellD_23, cellD_24, cellD_25, cellD_26, cellD_27, cellD_28, cellD_29, cellD_30, cellD_31, cellD_32, cellD_33, cellD_34, cellD_35, cellD_36, cellD_37, cellD_38, cellD_39, cellD_40, cellD_41, cellD_42, cellD_43, cellD_44, cellD_45, cellD_46, cellD_47, cellD_48, cellD_49, cellD_50, cellD_51, cellD_52, cellD_53
]
theorem lag_ds_flat_eq : flatLagDs = allLagDeltasData.reverse := by decide +kernel
def checkLagUChain : Bool := decide (cellUL_0 = cellD_0) && decide (cellUL_1 = cellD_1) && decide (cellUL_2 = cellD_2) && decide (cellUL_3 = cellD_3) && decide (cellUL_4 = cellD_4) && decide (cellUL_5 = cellD_5) && decide (cellUL_6 = cellD_6) && decide (cellUL_7 = cellD_7) && decide (cellUL_8 = cellD_8) && decide (cellUL_9 = cellD_9) && decide (cellUL_10 = cellD_10) && decide (cellUL_11 = cellD_11) && decide (cellUL_12 = cellD_12) && decide (cellUL_13 = cellD_13) && decide (cellUL_14 = cellD_14) && decide (cellUL_15 = cellD_15) && decide (cellUL_16 = cellD_16) && decide (cellUL_17 = cellD_17) && decide (cellUL_18 = cellD_18) && decide (cellUL_19 = cellD_19) && decide (cellUL_20 = cellD_20) && decide (cellUL_21 = cellD_21) && decide (cellUL_22 = cellD_22) && decide (cellUL_23 = cellD_23) && decide (cellUL_24 = cellD_24) && decide (cellUL_25 = cellD_25) && decide (cellUL_26 = cellD_26) && decide (cellUL_27 = cellD_27) && decide (cellUL_28 = cellD_28) && decide (cellUL_29 = cellD_29) && decide (cellUL_30 = cellD_30) && decide (cellUL_31 = cellD_31) && decide (cellUL_32 = cellD_32) && decide (cellUL_33 = cellD_33) && decide (cellUL_34 = cellD_34) && decide (cellUL_35 = cellD_35) && decide (cellUL_36 = cellD_36) && decide (cellUL_37 = cellD_37) && decide (cellUL_38 = cellD_38) && decide (cellUL_39 = cellD_39) && decide (cellUL_40 = cellD_40) && decide (cellUL_41 = cellD_41) && decide (cellUL_42 = cellD_42) && decide (cellUL_43 = cellD_43) && decide (cellUL_44 = cellD_44) && decide (cellUL_45 = cellD_45) && decide (cellUL_46 = cellD_46) && decide (cellUL_47 = cellD_47) && decide (cellUL_48 = cellD_48) && decide (cellUL_49 = cellD_49) && decide (cellUL_50 = cellD_50) && decide (cellUL_51 = cellD_51) && decide (cellUL_52 = cellD_52) && decide (cellUL_53 = cellD_53) && decide (cellUR_1 = cellD_0) && decide (cellUR_2 = cellD_1) && decide (cellUR_3 = cellD_2) && decide (cellUR_4 = cellD_3) && decide (cellUR_5 = cellD_4) && decide (cellUR_6 = cellD_5) && decide (cellUR_7 = cellD_6) && decide (cellUR_8 = cellD_7) && decide (cellUR_9 = cellD_8) && decide (cellUR_10 = cellD_9) && decide (cellUR_11 = cellD_10) && decide (cellUR_12 = cellD_11) && decide (cellUR_13 = cellD_12) && decide (cellUR_14 = cellD_13) && decide (cellUR_15 = cellD_14) && decide (cellUR_16 = cellD_15) && decide (cellUR_17 = cellD_16) && decide (cellUR_18 = cellD_17) && decide (cellUR_19 = cellD_18) && decide (cellUR_20 = cellD_19) && decide (cellUR_21 = cellD_20) && decide (cellUR_22 = cellD_21) && decide (cellUR_23 = cellD_22) && decide (cellUR_24 = cellD_23) && decide (cellUR_25 = cellD_24) && decide (cellUR_26 = cellD_25) && decide (cellUR_27 = cellD_26) && decide (cellUR_28 = cellD_27) && decide (cellUR_29 = cellD_28) && decide (cellUR_30 = cellD_29) && decide (cellUR_31 = cellD_30) && decide (cellUR_32 = cellD_31) && decide (cellUR_33 = cellD_32) && decide (cellUR_34 = cellD_33) && decide (cellUR_35 = cellD_34) && decide (cellUR_36 = cellD_35) && decide (cellUR_37 = cellD_36) && decide (cellUR_38 = cellD_37) && decide (cellUR_39 = cellD_38) && decide (cellUR_40 = cellD_39) && decide (cellUR_41 = cellD_40) && decide (cellUR_42 = cellD_41) && decide (cellUR_43 = cellD_42) && decide (cellUR_44 = cellD_43) && decide (cellUR_45 = cellD_44) && decide (cellUR_46 = cellD_45) && decide (cellUR_47 = cellD_46) && decide (cellUR_48 = cellD_47) && decide (cellUR_49 = cellD_48) && decide (cellUR_50 = cellD_49) && decide (cellUR_51 = cellD_50) && decide (cellUR_52 = cellD_51) && decide (cellUR_53 = cellD_52) && decide (cellUR_54 = cellD_53) && decide (cellUL_54 = 0)
theorem lag_u_chain_ok : checkLagUChain = true := by decide +kernel

end C1cLB
