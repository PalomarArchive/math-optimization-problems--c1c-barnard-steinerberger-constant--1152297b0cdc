module

public import AutocorrelationC1c.RegionCheckCore

@[expose] public section

namespace AutocorrelationC1c

theorem regionPhi_ok_5 : verifyRegionPhi 5 = true := by decide

theorem regionGLo_5_0 : verifyRegionGChunk 5 (dualRegions[5]!).aLoNum 0 = true := by decide
theorem regionGLo_5_1 : verifyRegionGChunk 5 (dualRegions[5]!).aLoNum 64 = true := by decide
theorem regionGLo_5_2 : verifyRegionGChunk 5 (dualRegions[5]!).aLoNum 128 = true := by decide
theorem regionGLo_5_3 : verifyRegionGChunk 5 (dualRegions[5]!).aLoNum 192 = true := by decide
theorem regionGLo_5_4 : verifyRegionGChunk 5 (dualRegions[5]!).aLoNum 256 = true := by decide
theorem regionGLo_5_5 : verifyRegionGChunk 5 (dualRegions[5]!).aLoNum 320 = true := by decide
theorem regionGLo_ok_5 : verifyRegionGAll 5 (dualRegions[5]!).aLoNum = true := by
  simp [verifyRegionGAll, regionGLo_5_0, regionGLo_5_1, regionGLo_5_2, regionGLo_5_3, regionGLo_5_4, regionGLo_5_5]

theorem regionGHi_5_0 : verifyRegionGChunk 5 (dualRegions[5]!).aHiNum 0 = true := by decide
theorem regionGHi_5_1 : verifyRegionGChunk 5 (dualRegions[5]!).aHiNum 64 = true := by decide
theorem regionGHi_5_2 : verifyRegionGChunk 5 (dualRegions[5]!).aHiNum 128 = true := by decide
theorem regionGHi_5_3 : verifyRegionGChunk 5 (dualRegions[5]!).aHiNum 192 = true := by decide
theorem regionGHi_5_4 : verifyRegionGChunk 5 (dualRegions[5]!).aHiNum 256 = true := by decide
theorem regionGHi_5_5 : verifyRegionGChunk 5 (dualRegions[5]!).aHiNum 320 = true := by decide
theorem regionGHi_ok_5 : verifyRegionGAll 5 (dualRegions[5]!).aHiNum = true := by
  simp [verifyRegionGAll, regionGHi_5_0, regionGHi_5_1, regionGHi_5_2, regionGHi_5_3, regionGHi_5_4, regionGHi_5_5]

end AutocorrelationC1c
